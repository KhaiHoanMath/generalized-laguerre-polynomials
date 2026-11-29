#!/usr/bin/env python3
"""Read-only RSS observation around a separately reviewed replay runner.

This wrapper does not inspect or change proof sources, cache metadata, or
compiler outputs. The child runner retains every scheduling/resource decision.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
tag = sys.argv[1]
if not re.fullmatch(r'[A-Za-z0-9_-]+', tag):
    raise SystemExit('Invalid log tag')
command = sys.argv[2:]
if not command:
    raise SystemExit('Missing runner command')
peaks = {}
started = time.time()
with (root / (tag + '.log')).open('w') as log:
    child = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT)
    try:
        while child.poll() is None:
            try:
                report = json.loads((root / 'replay-report.json').read_text())
                for item in report.get('running', []):
                    pid = int(item['pid'])
                    cmdline = Path(f'/proc/{pid}/cmdline').read_bytes().decode(errors='replace')
                    if str(root) not in cmdline or 'lean' not in cmdline:
                        continue
                    status = Path(f'/proc/{pid}/status').read_text()
                    match = re.search(r'^VmHWM:\s+(\d+)\s+kB', status, re.M)
                    if match:
                        name = item['module']
                        peaks[name] = max(peaks.get(name, 0), int(match.group(1)))
            except (OSError, ValueError, KeyError):
                pass
            time.sleep(0.1)
        code = child.wait()
    except BaseException:
        # A caller interruption requests the runner's own graceful drain.
        (root / 'PAUSE_REPLAY').touch()
        code = child.wait()
        raise
    finally:
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        report_binding = {}
        try:
            report_bytes = (root / 'replay-report.json').read_bytes()
            final_report = json.loads(report_bytes)
            report_binding = {
                'replay_report_sha256': hashlib.sha256(report_bytes).hexdigest(),
                'replay_report_complete': final_report.get('complete', False),
                'replay_report_stop_reason': final_report.get('stop_reason'),
                'replay_report_running_count': len(final_report.get('running', [])),
            }
        except (OSError, ValueError, TypeError) as error:
            report_binding = {'replay_report_capture_error': str(error)}
        data = {
            'command': command,
            'started_unix': started,
            'ended_unix': time.time(),
            'exit_code': child.returncode,
            'waited_children_peak_rss_kib': usage.ru_maxrss,
            'sampled_module_peak_rss_kib': peaks,
            'sampling_seconds': 0.1,
            'note': 'Per-module VmHWM samples are lower bounds; waited-child peak is kernel-reported for the entire pass.',
            **report_binding,
        }
        (root / (tag + '-resources.json')).write_text(json.dumps(data, indent=2) + '\n')
sys.exit(code)
