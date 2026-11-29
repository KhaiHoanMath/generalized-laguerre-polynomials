#!/usr/bin/env python3
"""Add hashed launch/resource evidence to an already verified scratch stage.

This optional packaging step changes no Lean source or existing provenance.
It requires the replay's final report to equal the report already staged by
stage_coarse_pnt.py, and writes a new metadata directory atomically.
"""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import fcntl
import json
import os
import shutil
import tempfile

from stage_coarse_pnt import PUBLISHED, REPLAY, ROOTS, digest, require, visible_replay_processes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', type=Path, required=True)
    parser.add_argument('--replay', type=Path, default=REPLAY)
    parser.add_argument('--final-resource-report', required=True,
                        help='Basename of the completed final pass resource report')
    args = parser.parse_args()
    stage, replay = args.stage.resolve(), args.replay.resolve()
    for protected in (PUBLISHED.resolve(), replay):
        require(stage != protected and protected not in stage.parents
                and stage not in protected.parents, 'Protected destination')
    manifest_bytes = (stage / 'provenance/manifest.json').read_bytes()
    manifest = json.loads(manifest_bytes)
    require(manifest.get('module_count') == 635 and manifest.get('roots') == list(ROOTS),
            'The destination is not the verified explicit-PNT stage')
    archived_report = (stage / 'provenance/replay/replay-report.json').read_bytes()
    destination = stage / 'provenance/replay-resources'
    require(not destination.exists(), 'Resource evidence already exists; no overwrite')
    with (replay / 'replay-parallel.lock').open('rb') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise RuntimeError('Replay is active')
        require(not visible_replay_processes(replay), 'A replay/compiler process is visible')
        for proc in Path('/proc').iterdir():
            if not proc.name.isdigit() or int(proc.name) == os.getpid():
                continue
            try:
                argv = (proc / 'cmdline').read_bytes().decode(errors='replace').split('\0')
                cwd = (proc / 'cwd').resolve()
            except (OSError, RuntimeError):
                continue
            for arg in argv:
                if Path(arg).name == 'measure_runner_resources.py':
                    script = (Path(arg) if Path(arg).is_absolute() else cwd / arg).resolve()
                    require(script.parent != replay, 'Resource-measurement wrapper is still running')
        report_bytes = (replay / 'replay-report.json').read_bytes()
        report = json.loads(report_bytes)
        require(report_bytes == archived_report, 'Replay no longer matches the staged proof snapshot')
        require(report.get('complete') is True and not report.get('running'),
                'Replay has not completed cleanly')
        names = ['parallel-provenance.json', 'measure_runner_resources.py']
        names += sorted(p.name for p in replay.glob('*-resources.json'))
        require(len(names) > 2, 'No finished resource report exists')
        inputs = {name: (replay / name).read_bytes() for name in names}
        final_name = args.final_resource_report
        require(final_name in inputs and final_name.endswith('-resources.json'),
                'The selected final resource report was not found')
        final_resource = json.loads(inputs[final_name])
        require(final_resource.get('exit_code') == 0,
                'The selected final resource-measured replay was not successful')
        require(final_resource.get('replay_report_complete') is True
                and final_resource.get('replay_report_sha256') == digest(report_bytes),
                'Resource measurement is not bound to this exact completed replay report')
        own_path = Path(__file__).resolve()
        own_bytes = own_path.read_bytes()
        temp = Path(tempfile.mkdtemp(prefix='.replay-resources-', dir=destination.parent))
        try:
            for name, data in inputs.items():
                (temp / name).write_bytes(data)
            (temp / own_path.name).write_bytes(own_bytes)
            record = dict(
                schema=1, generated_utc=datetime.now(timezone.utc).isoformat(),
                note='Launch and resource evidence only; no Lean source or existing proof record is changed.',
                staged_manifest_sha256=digest(manifest_bytes),
                final_replay_report_sha256=digest(report_bytes),
                final_resource_report=final_name,
                generator_sha256=digest(own_bytes),
                files={name: digest(data) for name, data in inputs.items()})
            (temp / 'manifest.json').write_text(json.dumps(record, indent=2) + '\n')
            require((replay / 'replay-report.json').read_bytes() == report_bytes,
                    'Replay report changed during packaging')
            require((stage / 'provenance/manifest.json').read_bytes() == manifest_bytes
                    and (stage / 'provenance/replay/replay-report.json').read_bytes() == archived_report,
                    'Verified stage changed during packaging')
            for name, data in inputs.items():
                require((replay / name).read_bytes() == data, 'Resource evidence changed: ' + name)
            require(own_path.read_bytes() == own_bytes, 'Packaging program changed during execution')
            require(not destination.exists(), 'Destination appeared during packaging')
            os.replace(temp, destination)
        except BaseException:
            shutil.rmtree(temp, ignore_errors=True)
            raise
    print(json.dumps(dict(destination=str(destination), files=len(inputs),
                          manifest_sha256=digest((destination / 'manifest.json').read_bytes())), indent=2))


if __name__ == '__main__':
    main()
