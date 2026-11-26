import Laguerre.Hermite
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation by odd power sums

In the imaginary quadratic block argument, the roots at infinity occur in opposite pairs.
Choosing one root from each pair gives signs. The Vandermonde estimate needed there
follows by applying successive factors of a Lagrange interpolation polynomial to the
sequence of moments. Together with Cauchy estimates, integrality of quadratic norms,
and the Hermite root bounds, this gives an explicit height bound from branch data.
The factorial divisibilities used to control integral jets are included as well.
-/

namespace Laguerre.Interpolation

open scoped BigOperators
open Finset

variable {b : ℕ}

/-- A moment after applying the factors `X - x h` for the indices in `S`. -/
noncomputable def filteredMoment (x w : Fin b → ℝ) (S : Finset (Fin b)) (t : ℕ) : ℝ :=
  ∑ j, w j * x j ^ t * ∏ h ∈ S, (x j - x h)

private theorem filteredMoment_insert (x w : Fin b → ℝ) {S : Finset (Fin b)}
    {h : Fin b} (hh : h ∉ S) (t : ℕ) :
    filteredMoment x w (insert h S) t =
      filteredMoment x w S (t + 1) - x h * filteredMoment x w S t := by
  classical
  unfold filteredMoment
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_insert hh, pow_succ]
  ring

/-- A bound on the first `b` moments bounds their values after multiplication
by any product of distinct interpolation factors of admissible degree. -/
theorem abs_filteredMoment_le (x w : Fin b → ℝ) {U B : ℝ}
    (hU : 0 ≤ U) (hx : ∀ j, |x j| ≤ U)
    (hM : ∀ t < b, |∑ j, w j * x j ^ t| ≤ B)
    (S : Finset (Fin b)) (t : ℕ) (ht : t + S.card < b) :
    |filteredMoment x w S t| ≤ B * (1 + U) ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => simpa [filteredMoment] using hM t (by simpa using ht)
  | @insert h S hh ih =>
    rw [Finset.card_insert_of_notMem hh] at ht ⊢
    rw [filteredMoment_insert x w hh, pow_succ]
    have h₁ := ih (t + 1) (by omega)
    have h₀ := ih t (by omega)
    calc
      _ ≤ |filteredMoment x w S (t + 1)| + |x h * filteredMoment x w S t| :=
        abs_sub _ _
      _ ≤ B * (1 + U) ^ S.card + U * (B * (1 + U) ^ S.card) := by
        rw [abs_mul]
        exact add_le_add h₁ (mul_le_mul (hx h) h₀ (abs_nonneg _) hU)
      _ = _ := by ring

private theorem filteredMoment_erase (x w : Fin b → ℝ) (j : Fin b) :
    filteredMoment x w (univ.erase j) 0 =
      w j * ∏ h ∈ univ.erase j, (x j - x h) := by
  classical
  unfold filteredMoment
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro k _ hkj
    have hk : k ∈ (univ.erase j : Finset (Fin b)) := by simp [hkj]
    rw [Finset.prod_eq_zero hk (sub_self _), mul_zero]

/-- Quantitative moment separation. If the nodes have modulus at most `U`
and separation at least `d`, each weight is controlled by any common
upper bound for the absolute values of the first `b` moments. -/
theorem weight_mul_separation_le (x w : Fin b → ℝ) {U B d : ℝ}
    (hU : 0 ≤ U) (hd : 0 ≤ d)
    (hx : ∀ j, |x j| ≤ U) (hsep : ∀ i j, i ≠ j → d ≤ |x i - x j|)
    (hM : ∀ t < b, |∑ j, w j * x j ^ t| ≤ B) (j : Fin b) :
    |w j| * d ^ (b - 1) ≤ B * (1 + U) ^ (b - 1) := by
  classical
  have hcard : (univ.erase j : Finset (Fin b)).card = b - 1 := by simp
  have hprod : d ^ (b - 1) ≤ ∏ h ∈ univ.erase j, |x j - x h| := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hd)
      (fun h hh => hsep j h (Ne.symm (Finset.mem_erase.mp hh).1))
  have ht : 0 + (univ.erase j : Finset (Fin b)).card < b := by
    rw [hcard]
    have := j.isLt
    omega
  have hs := abs_filteredMoment_le x w hU hx hM (univ.erase j) 0 ht
  rw [filteredMoment_erase, abs_mul, Finset.abs_prod, hcard] at hs
  exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans hs

/-- The signed odd moments used for opposite Hermite branches. Here `L` is
a lower bound for the positive nodes, `U` bounds their squares, and `d`
is a lower bound for the separation of the squares. -/
theorem signed_odd_moment_bound (node ε : Fin b → ℝ) {L U d B : ℝ}
    (hU : 0 ≤ U) (hd : 0 ≤ d) (hL : ∀ j, L ≤ |node j|)
    (hε : ∀ j, |ε j| = 1) (hnode : ∀ j, node j ^ 2 ≤ U)
    (hsep : ∀ i j, i ≠ j → d ≤ |node i ^ 2 - node j ^ 2|)
    (hM : ∀ t < b, |∑ j, ε j * node j ^ (2 * t + 1)| ≤ B) (j : Fin b) :
    L * d ^ (b - 1) ≤ B * (1 + U) ^ (b - 1) := by
  have h := weight_mul_separation_le (fun j => node j ^ 2) (fun j => ε j * node j)
    hU hd (fun k => by simpa only [abs_of_nonneg (sq_nonneg (node k))] using hnode k) hsep
    (fun t ht => by
      convert hM t ht using 2
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add, pow_one, pow_mul]
      ring) j
  rw [abs_mul, hε, one_mul] at h
  exact (mul_le_mul_of_nonneg_right (hL j) (pow_nonneg hd _)).trans h

/-- The denominator for a family of `r` unlabelled blocks of a common positive
size `m` divides the factorial of the total size. The proof singles out the
block containing a distinguished element. -/
theorem equal_block_factorials_dvd {m : ℕ} (hm : 0 < m) (r : ℕ) :
    m.factorial ^ r * r.factorial ∣ (r * m).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(r * m + m - 1).choose (m - 1) * q, ?_⟩
    calc
      ((r + 1) * m).factorial = (r * m + m).factorial := by rw [Nat.succ_mul]
      _ = (r * m + m).choose m * (r * m).factorial * m.factorial :=
        (Nat.add_choose_mul_factorial_mul_factorial _ _).symm
      _ = _ := by
        rw [Nat.choose_mul_add hm.ne', hq, Nat.factorial_succ, pow_succ]
        ring

/-- The simultaneous denominator of the terms in the implicit-root recursion.
The integer `a` is the size of its distinguished block. -/
theorem block_factorials_dvd {ι : Type*} (s : Finset ι) (size count : ι → ℕ)
    (positive : ∀ i ∈ s, 0 < size i) (a : ℕ) :
    a.factorial * (∏ i ∈ s, (size i).factorial ^ count i * (count i).factorial) ∣
      (a + ∑ i ∈ s, count i * size i).factorial := by
  have blocks := Finset.prod_dvd_prod_of_dvd
    (fun i => (size i).factorial ^ count i * (count i).factorial)
    (fun i => (count i * size i).factorial)
    (fun i hi => equal_block_factorials_dvd (positive i hi) (count i))
  exact (mul_dvd_mul_left a.factorial
    (blocks.trans (Nat.prod_factorial_dvd_factorial_sum s (fun i => count i * size i)))).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- The factorial denominator in the implicit-root recursion, with
`k = l + ∑ i, i * count i` over the positive indices in `s`. -/
theorem hermite_recursion_denominator_dvd (s : Finset ℕ) (count : ℕ → ℕ)
    (positive : ∀ i ∈ s, 0 < i) (l k : ℕ) (hk : l + ∑ i ∈ s, i * count i = k) :
    (3 * l).factorial *
        (∏ i ∈ s, (3 * i).factorial ^ count i * (count i).factorial) ∣
      (3 * k).factorial := by
  have h := block_factorials_dvd s (fun i => 3 * i) count
    (fun i hi => Nat.mul_pos (by decide) (positive i hi)) (3 * l)
  have hsum : 3 * l + ∑ i ∈ s, count i * (3 * i) = 3 * k := by
    rw [← hk, Nat.mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simpa only [hsum] using h

/-! ## The imaginary quadratic block bound -/

/-- The difference of the two block traces expressed in opposite branches. -/
noncomputable def blockDifference {b : ℕ} (ε : Fin b → ℝ) (G : Fin b → Fin b → ℂ)
    (k : Fin b) : ℂ := 2 * ∑ j, (ε j : ℂ) * G k j

/-- Integer quadratic norms force all the small block differences to vanish. -/
theorem blockDifference_eq_zero {b : ℕ} (ε : Fin b → ℝ) (G : Fin b → Fin b → ℂ)
    {M v ρ : ℝ} (hε : ∀ j, |ε j| = 1)
    (hG : ∀ k j, ‖G k j‖ ≤ 2 * M * v / ρ)
    (hN : ∀ k, ∃ m : ℕ, ‖blockDifference ε G k‖ ^ 2 = (m : ℝ))
    (hsmall : 4 * b * M * v / ρ < 1) (k : Fin b) : blockDifference ε G k = 0 := by
  have hnorm (j : Fin b) : ‖(ε j : ℂ) * G k j‖ ≤ 2 * M * v / ρ := by
    simpa [norm_mul, Real.norm_eq_abs, hε j] using hG k j
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hnorm j))
  have hbd : ‖blockDifference ε G k‖ < 1 := by
    rw [blockDifference, norm_mul, Complex.norm_two]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum (by norm_num : 0 ≤ (2 : ℝ))) ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc
      _ = 4 * b * M * v / ρ := by ring
      _ < 1 := hsmall
  obtain ⟨m, hm⟩ := hN k
  cases m with
  | zero =>
    apply norm_eq_zero.mp
    simp only [Nat.cast_zero] at hm
    nlinarith
  | succ m =>
    push_cast at hm
    nlinarith [Nat.cast_nonneg (α := ℝ) m, norm_nonneg (blockDifference ε G k),
      mul_pos (sub_pos.mpr hbd) (show 0 < 1 + ‖blockDifference ε G k‖ by positivity)]

/-- Each signed odd moment is small once every block difference vanishes.
The estimate loses only the factor coming from the number of selected branches. -/
theorem block_odd_moments_small {b : ℕ} (node ε : Fin b → ℝ) (G : Fin b → Fin b → ℂ)
    (c : ℤ) (hc : c ≠ 0) {M v ρ : ℝ} (hv : 0 < v)
    (hε : ∀ j, |ε j| = 1)
    (herr : ∀ (k j : Fin b), ‖G k j - (c : ℂ) * ((node j : ℂ) * Complex.I)^(2*k.val+1) * (v : ℂ)‖
      ≤ 2 * M * v^3 / ρ^3)
    (hzero : ∀ k, blockDifference ε G k = 0) (k : Fin b) :
    |∑ j, ε j * node j ^ (2*k.val+1)| ≤ 2 * b * M * v^2 / ρ^3 := by
  let d := 2*k.val+1
  let w : ℂ := (c : ℂ) * Complex.I^d * (v : ℂ)
  let f (j : Fin b) : ℂ := (ε j : ℂ) * (G k j - w * (node j : ℂ)^d)
  have hf (j : Fin b) : ‖f j‖ ≤ 2 * M * v^3 / ρ^3 := by
    have he : w * (node j : ℂ)^d = (c : ℂ) * ((node j : ℂ)*Complex.I)^d * (v : ℂ) := by
      dsimp [w]
      rw [mul_pow]
      ring
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, hε j, one_mul, he]
    exact herr k j
  have hnorm := (norm_sum_le _ f).trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf j))
  have hsum : ∑ j, (ε j : ℂ) * G k j = 0 := by
    exact (mul_eq_zero.mp (hzero k)).resolve_left (by norm_num)
  have heq : ∑ j, f j = -w * (((∑ j, ε j * node j ^ d : ℝ) : ℂ)) := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, hsum, zero_sub, neg_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hw : ‖w‖ = |(c : ℝ)| * v := by simp [w, norm_pow, Complex.norm_I, Real.norm_eq_abs,
    abs_of_pos hv, ← Complex.ofReal_intCast]
  rw [heq, norm_mul, norm_neg, hw, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hci : 1 ≤ |(c : ℝ)| := by exact_mod_cast (Int.one_le_abs hc)
  have hs : 0 ≤ |∑ j, ε j * node j ^ d| := abs_nonneg _
  apply (mul_le_mul_iff_right₀ hv).mp
  calc
    _ ≤ (|(c : ℝ)| * v) * |∑ j, ε j * node j ^ d| := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hci) (mul_nonneg hv.le hs)]
    _ ≤ _ := hnorm
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The elementary numerical estimates in the large-parameter contradiction,
written with integer powers to keep the constants exact. -/
theorem quadratic_power_estimates {n b : ℕ} (hn : 4 ≤ n) (hb : b ≤ n)
    {M v : ℝ} (hM₀ : 0 ≤ M) (hv₀ : 0 < v)
    (hM : M ≤ (n : ℝ)^(90*n^4)) (hv : v * (n : ℝ)^(500*n^4) ≤ 1) :
    4 * b * M * v * (2000 * (n : ℝ)^2) < 1 ∧
    2 * b * M * v^2 * (2000 * (n : ℝ)^2)^3 * (1 + 4 * n)^(b-1) *
      (12 * Real.sqrt n) * (36*(n : ℝ))^(b-1) < 1 := by
  let N : ℝ := n
  have h4 : 4 ≤ N := by dsimp [N]; exact_mod_cast hn
  have h1 : 1 < N := by linarith
  have h0 : 0 ≤ N := by linarith
  have hb' : (b : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hb
  have hni : n ≤ n^4 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ 4 by decide))
  have hrad : 2000 * N^2 ≤ N^8 := by
    have h64 := pow_le_pow_left₀ (by norm_num : 0 ≤ (4:ℝ)) h4 6
    calc
      _ ≤ N^6 * N^2 := mul_le_mul_of_nonneg_right (by norm_num at h64; linarith) (sq_nonneg _)
      _ = _ := by ring
  have hsum : 1 + 4*N ≤ N^3 := by
    nlinarith [sq_nonneg N, mul_nonneg (sub_nonneg.mpr h4) (sq_nonneg N),
      mul_nonneg (sub_nonneg.mpr h4) (by linarith : 0 ≤ N+1)]
  have h36 : 36 * N ≤ N^4 := by
    have h64 := pow_le_pow_left₀ (by norm_num : 0 ≤ (4:ℝ)) h4 3
    calc
      _ ≤ N^3 * N := mul_le_mul_of_nonneg_right (by norm_num at h64; linarith) h0
      _ = _ := by ring
  have h12 : 12 * Real.sqrt N ≤ N^3 := by
    have hsqrt : Real.sqrt N ≤ N := by
      nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg N,
        mul_nonneg (sub_nonneg.mpr h4) (by linarith : 0 ≤ N+4)]
    have h16 := pow_le_pow_left₀ (by norm_num : 0 ≤ (4:ℝ)) h4 2
    calc
      _ ≤ N^2 * N := mul_le_mul (by norm_num at h16; linarith) hsqrt (Real.sqrt_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hbase : 1 ≤ N^(500*n^4) := one_le_pow₀ h1.le
  have hv1 : v ≤ 1 :=
    (le_mul_of_one_le_right hv₀.le hbase).trans hv
  have fst : 4 * (b:ℝ) * M * (2000 * N^2) < N^(500*n^4) := by
    calc
      _ ≤ N * N * N^(90*n^4) * N^8 := by gcongr
      _ = N^(1+1+90*n^4+8) := by simp only [pow_add, pow_one]
      _ < _ := pow_lt_pow_right₀ h1 (by omega)
  have coeff :
      2 * b * M * (2000 * N^2)^3 * (1+4*N)^(b-1) *
      (12 * Real.sqrt N) * (36*N)^(b-1) < N^(500*n^4) := by
    calc
      _ ≤ N * N * N^(90*n^4) * (N^8)^3 * (N^3)^(b-1) * N^3 * (N^4)^(b-1) := by
        gcongr
        linarith
      _ = N^(1+1+90*n^4+8*3+3*(b-1)+3+4*(b-1)) := by
        simp only [pow_add, pow_one, pow_mul]
      _ < _ := pow_lt_pow_right₀ h1 (by omega)
  constructor
  · calc
      _ = v * (4 * (b:ℝ) * M * (2000 * N^2)) := by dsimp [N]; ring
      _ < v * N^(500*n^4) := mul_lt_mul_of_pos_left fst hv₀
      _ ≤ 1 := hv
  · let C := 2 * b * M * (2000 * N^2)^3 * (1+4*N)^(b-1) *
      (12 * Real.sqrt N) * (36*N)^(b-1)
    have hc : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ = v^2 * C := by dsimp [C, N]; ring
      _ ≤ v * C := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hv₀.le (sub_nonneg.mpr hv1)]) hc
      _ < v * N^(500*n^4) := mul_lt_mul_of_pos_left coeff hv₀
      _ ≤ 1 := hv

/-- The circle radius used in the Cauchy estimate for the odd part. -/
noncomputable def oddPartRadius (n : ℕ) : ℝ := (2000 * (n : ℝ)^2)⁻¹

/-- The final height bound in the imaginary quadratic block argument.
The analytic inputs are stated directly as inequalities on the branch
differences, and the arithmetic input is integrality of their squared norms.
All Hermite spacing and power estimates are discharged by the proof. -/
theorem imaginary_jet_parameter_bound {n b : ℕ} (hn : 4 ≤ n) (hn₂ : n = 2*b)
    {s M v : ℝ} (hs : 0 < s) (hM₀ : 0 ≤ M) (hv₀ : 0 < v) (hvs : v^2 * s = 1)
    (hM : M ≤ Real.exp (90 * (n : ℝ)^4 * Real.log n))
    (node ε : Fin b → ℝ) (G : Fin b → Fin b → ℂ) (c : ℤ) (hc : c ≠ 0)
    (hpos : ∀ j, 0 < node j) (hinj : Function.Injective node)
    (hroots : ∀ j, Laguerre.Hermite.hermiteValue ((node j : ℂ) * Complex.I) n = 0)
    (hε : ∀ j, |ε j| = 1)
    (hG : v ≤ oddPartRadius n / 2 → ∀ k j, ‖G k j‖ ≤ 2 * M * v / oddPartRadius n)
    (herr : v ≤ oddPartRadius n / 2 → ∀ (k j : Fin b),
      ‖G k j - (c : ℂ) * ((node j : ℂ)*Complex.I)^(2*k.val+1) * (v : ℂ)‖
      ≤ 2 * M * v^3 / (oddPartRadius n)^3)
    (hN : ∀ k, ∃ m : ℕ, ‖blockDifference ε G k‖^2 = (m : ℝ)) :
    Real.log s < 1000 * (n : ℝ)^4 * Real.log n := by
  by_contra! hlarge
  have hnp : 0 < n := by omega
  have hnr : 0 < (n : ℝ) := by positivity
  have hbig : (n : ℝ) ^ (1000*n^4) ≤ s := by
    apply (Real.log_le_log_iff (by positivity) hs).mp
    rw [Real.log_pow]
    push_cast
    linarith
  have hmPow : M ≤ (n : ℝ) ^ (90*n^4) := by
    calc
      _ ≤ _ := hM
      _ = Real.exp (↑(90*n^4 : ℕ) * Real.log n) := by push_cast; rfl
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hnr]
  have hh := mul_le_mul_of_nonneg_left hbig (sq_nonneg v)
  rw [hvs, show 1000*n^4 = (500*n^4)*2 by omega, pow_mul] at hh
  have hvPow : v * (n : ℝ) ^ (500*n^4) ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < v*(n:ℝ)^(500*n^4)+1 by positivity)]
  obtain ⟨hsmall, hsep⟩ := quadratic_power_estimates hn (by omega : b ≤ n) hM₀ hv₀ hmPow hvPow
  have hhalf : v ≤ oddPartRadius n / 2 := by
    have h := (quadratic_power_estimates hn (b := 1) (by omega) (M := 1) zero_le_one hv₀
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))) hvPow).1
    simp only [Nat.cast_one, mul_one] at h
    rw [oddPartRadius, inv_eq_one_div, div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hzero := blockDifference_eq_zero ε G hε (hG hhalf) hN (by
    simpa only [oddPartRadius, div_inv_eq_mul] using hsmall)
  have hmoment := block_odd_moments_small node ε G c hc hv₀ hε (herr hhalf) hzero
  have hnodes (j : Fin b) : node j ^ 2 ≤ 4 * n := by
    have h := Laguerre.Hermite.norm_le_of_hermite_root (hroots j)
    simp [Real.norm_eq_abs, abs_of_pos (hpos j)] at h
    have := pow_le_pow_left₀ (hpos j).le h 2
    nlinarith [Real.sq_sqrt hnr.le]
  have hbound := signed_odd_moment_bound node ε (U := 4*n) (d := 1/(36*(n:ℝ)))
    (L := 1/(12*Real.sqrt n)) (B := 2*b*M*v^2/(oddPartRadius n)^3)
    (by positivity) (by positivity)
    (fun j => by rw [abs_of_pos (hpos j)]; exact (Laguerre.Hermite.lower_bound_positive_node hnp
      (hpos j) (hroots j)).le)
    hε hnodes
    (fun i j hij => (Laguerre.Hermite.lower_bound_squared_node_distance hnp (hpos i)
      (hpos j) (fun eq => hij (hinj eq)) (hroots i) (hroots j)).le)
    (fun k hk => hmoment ⟨k,hk⟩) ⟨0,by omega⟩
  have hρ : oddPartRadius n = (2000 * (n:ℝ)^2)⁻¹ := rfl
  rw [hρ, inv_pow, div_inv_eq_mul] at hbound
  have hweight : 0 < 12 * Real.sqrt n * (36*(n : ℝ))^(b-1) := by positivity
  have h := mul_le_mul_of_nonneg_right hbound hweight.le
  have hnorm : 1 / (12*Real.sqrt n) * (1/(36*(n:ℝ)))^(b-1) *
      (12*Real.sqrt n*(36*(n:ℝ))^(b-1)) = 1 := by
    rw [one_div, one_div, inv_pow]
    field_simp
  rw [hnorm] at h
  apply (not_lt_of_ge h)
  calc
    _ = 2*b*M*v^2*(2000*(n:ℝ)^2)^3*(1+4*n)^(b-1)*(12*Real.sqrt n)*(36*n)^(b-1) := by ring
    _ < 1 := hsep

open Metric Filter
open scoped Topology

/-- The two pointwise estimates for an odd holomorphic branch difference.
Only oddness near the origin is used. -/
theorem cauchy_odd_part_estimates {f : ℂ → ℂ} {ρ M v : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hv : 0 ≤ v) (hsmall : v ≤ ρ/2)
    (hf : DiffContOnCl ℂ f (ball 0 ρ)) (hbd : ∀ z ∈ sphere (0:ℂ) ρ, ‖f z‖ ≤ M)
    (hodd : ∀ z ∈ ball (0:ℂ) ρ, f (-z) = -f z) :
    ‖f v‖ ≤ 2 * M * v / ρ ∧ ‖f v - deriv f 0 * (v : ℂ)‖ ≤ 2 * M * v^3 / ρ^3 := by
  have h0 : f 0 = 0 := by
    have h := hodd 0 (mem_ball_self hρ)
    rw [neg_zero] at h
    linear_combination h / 2
  have he : (fun x => f (-x)) =ᶠ[𝓝 (0:ℂ)] (fun x => -f x) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ) hodd
  have hsecond : iteratedDeriv 2 f 0 = 0 := by
    have h := he.iteratedDeriv_eq 2
    rw [iteratedDeriv_comp_neg, iteratedDeriv_fun_neg] at h
    norm_num at h
    linear_combination h / 2
  let t : ℝ := v / ρ
  have ht0 : 0 ≤ t := div_nonneg hv hρ.le
  have ht : t ≤ 1/2 := (div_le_iff₀ hρ).mpr (by linarith)
  have ht1 : t < 1 := by linarith
  have hin : (v : ℂ) ∈ ball (0:ℂ) ρ := by
    rw [mem_ball_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    linarith
  let a (j : ℕ) := ((j.factorial : ℂ)⁻¹ * (v : ℂ)^j * iteratedDeriv j f 0)
  have hseries : HasSum a (f v) := by
    simpa only [a, sub_zero, smul_eq_mul, mul_assoc] using Complex.hasSum_taylorSeries_on_ball
      hf.differentiableOn hin
  have hcoef (j : ℕ) : ‖a j‖ ≤ M * t ^ j := by
    have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ hf hbd
    have hj : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    dsimp [a]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hv]
    calc
      _ ≤ (↑j.factorial)⁻¹ * v^j * (↑j.factorial * M / ρ^j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by dsimp [t]; rw [div_pow]; field_simp
  have bound (j : ℕ) : M * t^j / (1-t) ≤ 2*M*t^j := by
    apply (div_le_iff₀ (by linarith)).mpr
    have hpos : 0 ≤ M * t^j := by positivity
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr ht)]
  have hone := (norm_sub_le_of_geometric_bound_of_hasSum ht1 hcoef hseries 1).trans (bound 1)
  have hthree := (norm_sub_le_of_geometric_bound_of_hasSum ht1 hcoef hseries 3).trans (bound 3)
  have ha0 : a 0 = 0 := by simp [a, h0]
  have ha1 : a 1 = deriv f 0 * v := by simp [a, mul_comm]
  have ha2 : a 2 = 0 := by simp [a, hsecond]
  constructor
  · simpa [Finset.sum_range_succ, ha0, t, mul_div_assoc] using hone
  · rw [norm_sub_rev]
    simpa [Finset.sum_range_succ, ha0, ha1, ha2, t, div_pow, mul_div_assoc] using hthree

open Polynomial ComplexConjugate

/-- For a purely imaginary algebraic integer of degree at most two, the
squared complex modulus is a nonnegative integer. -/
theorem norm_sq_integer_of_quadratic {z : ℂ} (hz : IsIntegral ℤ z)
    (hdeg : (minpoly ℚ z).natDegree ≤ 2) (hconj : conj z = -z) :
    ∃ m : ℕ, ‖z‖ ^ 2 = (m : ℝ) := by
  let p := minpoly ℤ z
  have hp : p.Monic := minpoly.monic hz
  have hd : p.natDegree ≤ 2 := by
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, hp.natDegree_map] at hdeg
  let q : Polynomial ℤ := X^(2-p.natDegree)*p
  have hq : q.Monic := (Polynomial.monic_X_pow _).mul hp
  have hdq : q.natDegree = 2 := by
    dsimp [q]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hp.ne_zero, natDegree_X_pow]
    omega
  have hq2 : q.coeff 2 = 1 := hdq ▸ hq.coeff_natDegree
  have hev : aeval z q = 0 := by
    dsimp [q]; rw [map_mul, show aeval z p = 0 from minpoly.aeval ℤ z, mul_zero]
  rw [Polynomial.aeval_eq_sum_range' (n := 3) (by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at hev
  simp [hq2] at hev
  have hre : z.re = 0 := by
    have h := congrArg Complex.re hconj
    simp at h
    linarith
  have hreal := congrArg Complex.re hev
  simp [Complex.mul_re, pow_two, hre] at hreal
  have hs : ‖z‖^2 = (q.coeff 0 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre]
    nlinarith
  have hpos : 0 ≤ q.coeff 0 := by exact_mod_cast (hs ▸ sq_nonneg ‖z‖)
  refine ⟨(q.coeff 0).toNat, hs.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hpos).symm

/-- The field-theoretic form for an element of a quadratic block field in ℂ. -/
theorem norm_sq_integer_of_mem_quadratic (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (hK : Module.finrank ℚ K = 2)
    {z : ℂ} (hmem : z ∈ K) (hz : IsIntegral ℤ z) (hconj : conj z = -z) :
    ∃ m : ℕ, ‖z‖ ^ 2 = (m : ℝ) := by
  let ζ : K := ⟨z, hmem⟩
  have hd := minpoly.natDegree_le (A := ℚ) ζ
  rw [hK] at hd
  apply norm_sq_integer_of_quadratic hz _ hconj
  change (minpoly ℚ (K.val ζ)).natDegree ≤ 2
  rwa [minpoly.algHom_eq K.val K.val.injective ζ]

/-- Proposition on the imaginary block field, from the holomorphic branches
and their prescribed odd jets.  The hypotheses record the branch data
constructed by Laurent interpolation and the coefficient-height estimate. -/
theorem imaginary_quadratic_parameter_bound {n b : ℕ} (hn : 4 ≤ n) (hn₂ : n = 2*b)
    {s M v : ℝ} (hs : 0 < s) (hM₀ : 0 ≤ M) (hv : 0 < v) (hvs : v^2*s = 1)
    (hM : M ≤ Real.exp (90*(n : ℝ)^4*Real.log n))
    (node ε : Fin b → ℝ) (f : Fin b → Fin b → ℂ → ℂ) (c : ℤ) (hc : c ≠ 0)
    (hpos : ∀ j, 0 < node j) (hinj : Function.Injective node)
    (hroots : ∀ j, Laguerre.Hermite.hermiteValue ((node j : ℂ)*Complex.I) n = 0)
    (hε : ∀ j, |ε j| = 1)
    (hholo : ∀ k j, DiffContOnCl ℂ (f k j) (ball 0 (oddPartRadius n)))
    (hbd : ∀ k j z, z ∈ sphere (0:ℂ) (oddPartRadius n) → ‖f k j z‖ ≤ M)
    (hodd : ∀ k j z, z ∈ ball (0:ℂ) (oddPartRadius n) → f k j (-z) = -f k j z)
    (hder : ∀ (k j : Fin b), deriv (f k j) 0 = (c : ℂ)*((node j : ℂ)*Complex.I)^(2*k.val+1))
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hK : Module.finrank ℚ K = 2)
    (hmem : ∀ k, blockDifference ε (fun i j => f i j v) k ∈ K)
    (hint : ∀ k, IsIntegral ℤ (blockDifference ε (fun i j => f i j v) k))
    (hconj : ∀ k, conj (blockDifference ε (fun i j => f i j v) k) =
      -blockDifference ε (fun i j => f i j v) k) :
    Real.log s < 1000 * (n : ℝ)^4 * Real.log n := by
  have hn' : 0 < n := by omega
  have hρ : 0 < oddPartRadius n := by unfold oddPartRadius; positivity
  apply imaginary_jet_parameter_bound hn hn₂ hs hM₀ hv hvs hM node ε (fun i j => f i j v)
    c hc hpos hinj hroots hε
  · intro hsmall k j
    exact (cauchy_odd_part_estimates hρ hM₀ hv.le hsmall (hholo k j) (hbd k j) (hodd k j)).1
  · intro hsmall k j
    rw [← hder k j]
    exact (cauchy_odd_part_estimates hρ hM₀ hv.le hsmall (hholo k j) (hbd k j) (hodd k j)).2
  · intro k
    exact norm_sq_integer_of_mem_quadratic K hK (hmem k) (hint k) (hconj k)

end Laguerre.Interpolation

/-! ## Factorial denominators of the reduced jet matrix -/

namespace Laguerre.Interpolation
open PowerSeries Finset
open scoped BigOperators

variable {A : Type*} [Ring A] (S : Subring A)

/-- The chosen integral subring contains the factorial-scaled coefficients. -/
def FactorialCoefficients (d : ℕ) (U : PowerSeries A) : Prop :=
  ∀ k, (d*k).factorial • coeff k U ∈ S

private theorem factorial_term {d i j : ℕ} {x y : A}
    (hx : (d*i).factorial • x ∈ S) (hy : (d*j).factorial • y ∈ S) :
    (d*(i+j)).factorial • (x*y) ∈ S := by
  obtain ⟨c,hc⟩ := Nat.factorial_mul_factorial_dvd_factorial_add (d*i) (d*j)
  rw [Nat.mul_add, hc, Nat.mul_comm _ c, ← smul_smul]
  apply S.nsmul_mem
  have h := S.mul_mem hx hy
  rwa [smul_mul_assoc, mul_smul_comm, smul_smul] at h

/-- Taking the product of factorially integral series preserves the same
factorial bound, including for matrices. -/
theorem FactorialCoefficients.mul {d : ℕ} {U V : PowerSeries A}
    (hU : FactorialCoefficients S d U) (hV : FactorialCoefficients S d V) :
    FactorialCoefficients S d (U*V) := by
  intro k
  rw [coeff_mul, Finset.smul_sum]
  apply S.sum_mem
  rintro ⟨i,j⟩ hij
  obtain rfl : i+j = k := mem_antidiagonal.mp hij
  exact factorial_term S (hU i) (hV j)

/-- Once the normalized coefficients of a branch are integral, the
coefficients of all its monomials obey the same factorial denominator. -/
theorem FactorialCoefficients.pow {d : ℕ} {U : PowerSeries A}
    (hU : FactorialCoefficients S d U) (j : ℕ) :
    FactorialCoefficients S d (U^j) := by
  induction j with
  | zero =>
    intro k
    by_cases hk : k = 0
    · subst k; simp
    · simp [PowerSeries.coeff_one, hk]
  | succ j ih =>
    rw [pow_succ]
    exact FactorialCoefficients.mul S ih hU

/-- If the constant coefficient is the identity, the reciprocal has the same
factorial denominators as the given matrix series. -/
theorem FactorialCoefficients.invOfUnit {d : ℕ} {U : PowerSeries A}
    (hU : FactorialCoefficients S d U) (h₀ : constantCoeff U = 1) :
    U * invOfUnit U 1 = 1 ∧ FactorialCoefficients S d (invOfUnit U 1) := by
  refine ⟨PowerSeries.mul_invOfUnit _ _ h₀, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [coeff_invOfUnit]
    by_cases hk : k = 0
    · subst k; simp
    · simp only [if_neg hk, inv_one, Units.val_one, neg_one_mul, smul_neg]
      apply S.neg_mem
      rw [Finset.smul_sum]
      apply S.sum_mem
      rintro ⟨i,j⟩ hij
      by_cases hj : j < k
      · rw [if_pos hj]
        have hsum := mem_antidiagonal.mp hij
        rw [← hsum]
        exact factorial_term S (hU _) (ih j hj)
      · simp [if_neg hj]

/-- Multiplication by the final parameter shifts the coefficient of order
`2k` to order `2k-1`. For the paper's scale `d=3` this is `(6k-3)!`. -/
theorem reduced_jet_factorial_bound {O B : PowerSeries A}
    (hO : FactorialCoefficients S 3 O) (hB : FactorialCoefficients S 3 B)
    (h₀ : constantCoeff O = 1) {k : ℕ} (hk : 0 < k) :
    (6*k-3).factorial • coeff (2*k) (X*(invOfUnit O 1*B)) ∈ S := by
  obtain ⟨_,hI⟩ := FactorialCoefficients.invOfUnit S hO h₀
  have h := FactorialCoefficients.mul S hI hB (2*k-1)
  rw [show 2*k = (2*k-1)+1 by omega, coeff_succ_X_mul]
  simpa only [show 3*(2*k-1) = 6*k-3 by omega] using h

/-- The subring of rational matrices with integer entries. -/
def integerMatrices (ι : Type*) [Fintype ι] [DecidableEq ι] : Subring (Matrix ι ι ℚ) :=
  ((Int.castRingHom ℚ).mapMatrix : Matrix ι ι ℤ →+* Matrix ι ι ℚ).range

theorem mem_integerMatrices_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) :
    A ∈ integerMatrices ι ↔ ∀ i j, ∃ z : ℤ, A i j = z := by
  constructor
  · rintro ⟨B,rfl⟩ i j
    exact ⟨B i j,rfl⟩
  · intro h
    choose B hB using h
    exact ⟨B, Matrix.ext (fun i j => (hB i j).symm)⟩

/-- The entrywise denominator `(6k-3)!` for the coefficient of the
reduced odd jet matrix, from the input substitution-series denominators. -/
theorem reduced_jet_matrix_denominators {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O B : PowerSeries (Matrix ι ι ℚ)} (h₀ : constantCoeff O = 1)
    (hO : ∀ a i j, ∃ z : ℤ, ((3*a).factorial : ℚ) * coeff a O i j = z)
    (hB : ∀ a i j, ∃ z : ℤ, ((3*a).factorial : ℚ) * coeff a B i j = z)
    {k : ℕ} (hk : 0 < k) (i j : ι) :
    ∃ z : ℤ, ((6*k-3).factorial : ℚ) * coeff (2*k) ((X : PowerSeries (Matrix ι ι ℚ))*(invOfUnit O 1*B)) i j = z := by
  have hfac (U : PowerSeries (Matrix ι ι ℚ))
      (h : ∀ a i j, ∃ z : ℤ, ((3*a).factorial : ℚ) * coeff a U i j = z) :
      FactorialCoefficients (integerMatrices ι) 3 U := by
    intro a
    apply (mem_integerMatrices_iff _).2
    simpa only [Matrix.smul_apply, nsmul_eq_mul] using h a
  have h := reduced_jet_factorial_bound (integerMatrices ι) (hfac O hO) (hfac B hB) h₀ hk
  simpa only [Matrix.smul_apply, nsmul_eq_mul] using (mem_integerMatrices_iff _).mp h i j

end Laguerre.Interpolation

namespace Laguerre.Interpolation
open Polynomial ComplexConjugate Finset
open scoped BigOperators

/-- Summing a polynomial over a block gives an element of the fixed field
of every subgroup preserving that block. -/
theorem polynomial_block_sum_mem_fixedField {F L : Type*} [Field F] [Field L] [Algebra F L]
    (H : Subgroup (L ≃ₐ[F] L)) (B : Finset L) (P : Polynomial F)
    (hB : ∀ σ ∈ H, B.map σ.toEquiv.toEmbedding = B) :
    (∑ z ∈ B, aeval z P) ∈ IntermediateField.fixedField H := by
  apply (IntermediateField.mem_fixedField_iff _ _).2
  intro σ hσ
  rw [map_sum]
  calc
    _ = ∑ z ∈ B, aeval (σ z) P := by
      apply sum_congr rfl
      intro z _
      exact (Polynomial.aeval_algHom_apply σ.toAlgHom z P).symm
    _ = ∑ z ∈ B.map σ.toEquiv.toEmbedding, aeval z P := by rw [sum_map]; rfl
    _ = _ := by rw [hB σ hσ]

/-- Conjugation preserves every quadratic subfield of the complex numbers. -/
theorem conj_mem_quadratic (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : Module.finrank ℚ K = 2) {z : ℂ} (hz : z ∈ K) : conj z ∈ K := by
  let : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hK }
  let σ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let x : K := ⟨z,hz⟩
  have h := σ.restrictNormal_commutes K x
  exact h ▸ (σ.restrictNormal K x).property

private theorem int_aeval_integral {z : ℂ} (hz : IsIntegral ℤ z) (P : Polynomial ℤ) :
    IsIntegral ℤ (aeval z P) := by
  change aeval z P ∈ integralClosure ℤ ℂ
  apply (Algebra.adjoin_le (S := integralClosure ℤ ℂ) (Set.singleton_subset_iff.mpr hz))
  exact Polynomial.aeval_mem_adjoin_singleton ℤ z

/-- The trace sums are algebraic integers and their difference has integral
squared norm in the imaginary quadratic block field. The roots in the chosen
block are the chosen members of the conjugate pairs. -/
theorem paired_block_norm_integral {b : ℕ} (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (hK : Module.finrank ℚ K = 2)
    (z : Fin b → ℂ) (hz : ∀ j, IsIntegral ℤ (z j)) (P : Polynomial ℤ)
    (hmem : ∑ j, aeval (z j) P ∈ K) :
    ∃ m : ℕ, ‖(∑ j, aeval (z j) P) - conj (∑ j, aeval (z j) P)‖^2 = (m : ℝ) := by
  let t : ℂ := ∑ j, aeval (z j) P
  have ht : IsIntegral ℤ t := by
    change t ∈ integralClosure ℤ ℂ
    exact (integralClosure ℤ ℂ).sum_mem (fun j _ => int_aeval_integral (hz j) P)
  have hσ : IsIntegral ℤ (conj t) := ht.map (Complex.conjAe.restrictScalars ℤ).toAlgHom
  exact norm_sq_integer_of_mem_quadratic K hK (K.sub_mem hmem (conj_mem_quadratic K hK hmem))
    (ht.sub hσ) (by simp [sub_eq_add_neg, add_comm])

/-- The representative of a conjugate pair chosen by a block sign. -/
noncomputable def selectedBranch (ε : ℝ) (z : ℂ) : ℂ := if ε=1 then z else conj z

/-- For actual integer polynomial values on conjugate pairs, a single
fixed-field membership for the selected block suffices for the squared-norm
condition in the height argument. -/
theorem blockDifference_norm_of_paired_roots {b : ℕ} (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (hK : Module.finrank ℚ K = 2)
    (z y : Fin b → ℂ) (ε : Fin b → ℝ) (G : Fin b → Fin b → ℂ) (k : Fin b)
    (hz : ∀ j, IsIntegral ℤ (z j)) (hε : ∀ j, |ε j| = 1)
    (hchoice : ∀ j, y j = selectedBranch (ε j) (z j)) (P : Polynomial ℤ)
    (hG : ∀ j, 2*G k j = aeval (z j) P - aeval (conj (z j)) P)
    (hmem : ∑ j, aeval (y j) P ∈ K) :
    ∃ m : ℕ, ‖blockDifference ε G k‖^2 = (m : ℝ) := by
  let σ : ℂ →ₐ[ℤ] ℂ := (Complex.conjAe.restrictScalars ℤ).toAlgHom
  have hval (w : ℂ) : aeval (conj w) P = conj (aeval w P) :=
    Polynomial.aeval_algHom_apply σ w P
  have hpair (j : Fin b) : 2*((ε j : ℂ)* G k j) = aeval (y j) P - conj (aeval (y j) P) := by
    have hsign : ε j = 1 ∨ ε j = -1 := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hε j)
    rw [hchoice j]
    obtain h | h := hsign
    · simpa [selectedBranch, h, hval] using hG j
    · have hd := hG j
      rw [hval] at hd
      simp [selectedBranch, h, hval, show (-1:ℝ) ≠ 1 by norm_num, mul_comm] 
      linear_combination -hd
  have heq : blockDifference ε G k = (∑ j, aeval (y j) P) - conj (∑ j, aeval (y j) P) := by
    rw [blockDifference, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl (fun j _ => hpair j)
  rw [heq]
  apply paired_block_norm_integral K hK y _ P hmem
  intro j
  rw [hchoice j,selectedBranch]
  split_ifs
  · exact hz j
  · exact (hz j).map σ

end Laguerre.Interpolation

namespace Laguerre.Interpolation
open Finset
open scoped BigOperators

/-- The denominators in the exponential expansion divide the factorial of
the number of labels in the corresponding cycle type. -/
theorem cycle_denominator_dvd (s : Finset ℕ) (r : ℕ → ℕ)
    (hm : ∀ m ∈ s, 0 < m) :
    (∏ m ∈ s, m^(r m)*(r m).factorial) ∣ (∑ m ∈ s, r m*m).factorial := by
  have h := block_factorials_dvd s id r hm 0
  simp only [id_eq, Nat.factorial_zero, one_mul, Nat.zero_add] at h
  refine (Finset.prod_dvd_prod_of_dvd _ _ ?_).trans h
  intro m hms
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (Nat.dvd_factorial (hm m hms) le_rfl) _) dvd_rfl

/-- For cycles of length at least three, their total length is bounded by
three times their weight. In particular `(3l)!` clears every such denominator. -/
theorem coefficient_cycle_denominator_dvd (s : Finset ℕ) (r : ℕ → ℕ)
    (hm : ∀ m ∈ s, 3 ≤ m) (l : ℕ) (hl : ∑ m ∈ s, r m*(m-2) = l) :
    (∏ m ∈ s, m^(r m)*(r m).factorial) ∣ (3*l).factorial := by
  refine (cycle_denominator_dvd s r (fun m hs => by have := hm m hs; omega)).trans
    (Nat.factorial_dvd_factorial ?_)
  rw [← hl, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hms
  have h := Nat.mul_le_mul_left (r m) (show m ≤ 3*(m-2) by have := hm m hms; omega)
  simpa only [Nat.mul_left_comm (r m) 3] using h

/-- Every Taylor contribution in the implicit branch recursion becomes
integral after multiplication by `(3k)!`. The statement applies to the
quotient algebra `ℚ[T]/(h_n)`, whose integral coefficients form a subring. -/
theorem implicit_hermite_term_integral {A : Type*} [CommRing A] [Algebra ℚ A] (S : Subring A)
    (indices : Finset ℕ) (r : ℕ → ℕ) (l k : ℕ) (c : A) (u : ℕ → A)
    (hpos : ∀ i ∈ indices, 0 < i) (hweight : l + ∑ i ∈ indices, i*r i = k)
    (hc : ((3*l).factorial : A)*c ∈ S)
    (hu : ∀ i ∈ indices, ((3*i).factorial : A)*u i ∈ S) :
    algebraMap ℚ A (((3*k).factorial : ℚ) / (∏ i ∈ indices, (r i).factorial : ℕ)) *
      (c * ∏ i ∈ indices, (u i)^(r i)) ∈ S := by
  let W := (3*l).factorial * ∏ i ∈ indices, (3*i).factorial ^ r i
  let Q := ∏ i ∈ indices, (r i).factorial
  have hd : W*Q ∣ (3*k).factorial := by
    simpa only [W,Q,Finset.prod_mul_distrib,Nat.mul_assoc] using
      hermite_recursion_denominator_dvd indices r hpos l k hweight
  obtain ⟨t,ht⟩ := hd
  have hQ : (Q : ℚ) ≠ 0 := by dsimp [Q]; positivity
  have hratio : ((3*k).factorial : ℚ)/(Q : ℚ) = (t : ℚ)*(W : ℚ) := by
    rw [ht]
    push_cast
    field_simp
  have hp : (∏ i ∈ indices, (((3*i).factorial : A)*u i)^(r i)) ∈ S :=
    S.prod_mem (fun i hi => S.pow_mem (hu i hi) (r i))
  have hscaled := S.mul_mem hc hp
  simp_rw [mul_pow] at hscaled
  rw [Finset.prod_mul_distrib] at hscaled
  have heq : (W : A) * (c * ∏ i ∈ indices, u i ^ r i) ∈ S := by
    dsimp [W]
    push_cast
    convert hscaled using 1
    ring
  change algebraMap ℚ A (((3*k).factorial : ℚ)/(Q : ℚ)) * (c * ∏ i ∈ indices, u i ^ r i) ∈ S
  rw [hratio, map_mul, map_natCast, map_natCast, mul_assoc]
  change (t : A) * ((W : A) * (c * ∏ i ∈ indices, u i ^ r i)) ∈ S.toSubsemiring
  simpa only [nsmul_eq_mul] using S.nsmul_mem heq t

end Laguerre.Interpolation
