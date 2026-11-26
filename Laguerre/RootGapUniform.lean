import Laguerre.RootCrossingAssembly

/-!
# The uniform root gap

The actual local crossing signs supply the upper boundary sign globally.
The half-plane maximum principle and the Hermite asymptotics then propagate
the Schur estimate to every real parameter at least one. These theorems
have no supplied root-gap, boundary-sign, or representing-measure input.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex

/-- Every actual normalized holomorphic root modulus has nonnegative
imaginary upper boundary values on the entire real axis. -/
theorem nonnegative_root_modulus_boundary (n : ℕ) : NonnegativeRootModulusBoundary n :=
  nonnegativeRootModulusBoundary_of_crossing_samples (rootModulusCrossingSignSamples n)

/-- The strict Schur gap holds for every actual root and every real
parameter at least one. No analytic representation is assumed. -/
theorem schur_root_gap_of_one_le {n : ℕ} {s : ℝ} (hs : 1 ≤ s)
    {z : ℂ} (hz : (H n (s:ℂ)).IsRoot z) :
    schurConstant*((n:ℝ)+1) < ‖z‖-s+1 :=
  root_gap_of_nonnegative_root_modulus_boundary (nonnegative_root_modulus_boundary n) hs hz

/-- The uniform numerical root gap used in the arithmetic argument. -/
theorem quarter_root_gap_of_one_le {n : ℕ} {s : ℝ} (hs : 1 ≤ s)
    {z : ℂ} (hz : (H n (s:ℂ)).IsRoot z) :
    (n:ℝ)/4 < ‖z‖-s+1 :=
  quarter_root_gap_of_nonnegative_root_modulus_boundary
    (nonnegative_root_modulus_boundary n) hs hz

/-- Natural-parameter form of the gap, with no degree threshold or upper
restriction on the positive integral parameter. -/
theorem quarter_root_gap_nat (n s : ℕ) (hs : 0 < s)
    {z : ℂ} (hz : (H n (s:ℂ)).IsRoot z) :
    (n:ℝ)/4 < ‖z‖-(s:ℝ)+1 :=
  quarter_root_gap_of_one_le (by exact_mod_cast hs) (by simpa using hz)

end Laguerre
