import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Half-plane preservation for finite polynomial convolution

The elementary analytic ingredient is the polar derivative
`n p + (α-X) p'`.  Its half-plane property follows from the logarithmic
derivative formula and the finite Cauchy--Schwarz inequality, retaining
root multiplicities.  This is the ingredient used in the inductive
half-plane form of the Grace theorem.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Finset Complex
open scoped ComplexConjugate

/-- Nonvanishing on the closed half-plane to the right of the line `Re z = b`. -/
def StrictLeft (b : ℝ) (p : ℂ[X]) : Prop := ∀ z : ℂ, b ≤ z.re → p.eval z ≠ 0

/-- The polar derivative with degree bound `n`. -/
def polarDerivative (n : ℕ) (α : ℂ) (p : ℂ[X]) : ℂ[X] :=
  C (n : ℂ) * p + (C α - X) * derivative p

private theorem normSq_sum_le {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    normSq (∑ i, u i) ≤ (Fintype.card ι : ℝ) * ∑ i, normSq (u i) := by
  have hre := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) (fun i => (u i).re)
  have him := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) (fun i => (u i).im)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hre him
  simp only [normSq_apply, re_sum, im_sum, sum_add_distrib, ← sq]
  nlinarith

private theorem polar_sum_ne_zero {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (hcard : Fintype.card ι ≤ n) (b : ℝ) (r : ι → ℂ) (hr : ∀ i, (r i).re < b)
    (α z : ℂ) (hα : b ≤ α.re) (hz : b ≤ z.re) :
    (n : ℂ) + (α-z) * ∑ i, (z-r i)⁻¹ ≠ 0 := by
  classical
  by_cases hι : Nonempty ι
  · let := hι
    let u : ι → ℂ := fun i => (z-r i)⁻¹
    let S : ℂ := ∑ i, u i
    have hu (i : ι) : (z.re-b) * normSq (u i) < (u i).re := by
      have hw : z-r i ≠ 0 := by
        intro he
        have hre := congrArg Complex.re he
        simp only [sub_re, zero_re] at hre
        linarith [hr i]
      have hnq : 0 < normSq (z-r i) := normSq_pos.mpr hw
      dsimp [u]
      rw [normSq_inv, inv_re, div_eq_mul_inv]
      apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hnq)
      simp only [sub_re]
      linarith [hr i]
    have hsum : (z.re-b) * (∑ i, normSq (u i)) < S.re := by
      simpa [S, mul_sum, re_sum] using
        (sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset ι).Nonempty)
          (fun i _ => hu i))
    have hcs : normSq S ≤ (n : ℝ) * ∑ i, normSq (u i) := by
      refine (normSq_sum_le u).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (sum_nonneg fun i _ => normSq_nonneg (u i))
    have hstrict : (z.re-b) * normSq S < (n : ℝ) * S.re := by
      calc
        (z.re-b) * normSq S ≤ (z.re-b) * ((n : ℝ) * ∑ i, normSq (u i)) :=
          mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hz)
        _ = (n : ℝ) * ((z.re-b) * ∑ i, normSq (u i)) := by ring
        _ < (n : ℝ) * S.re :=
          mul_lt_mul_of_pos_left hsum (by exact_mod_cast hn)
    intro hzero
    have hreal := congrArg Complex.re (congrArg (fun w : ℂ => w * conj S) hzero)
    simp only [zero_mul] at hreal
    change (((n : ℂ) + (α-z)*S) * conj S).re = (0 : ℂ).re at hreal
    rw [add_mul, mul_assoc, mul_conj] at hreal
    simp only [add_re, mul_re, natCast_re, natCast_im, conj_re, mul_zero,
      zero_mul, sub_zero, ofReal_re, ofReal_im, sub_re, zero_re] at hreal
    nlinarith [mul_nonneg (sub_nonneg.mpr hα) (normSq_nonneg S)]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp only [sum_of_isEmpty, mul_zero, add_zero]
    exact_mod_cast hn.ne'

/-- Polar differentiation preserves strict left-half-plane roots, even when
the degree of `p` is smaller than the chosen bound. -/
theorem StrictLeft.polarDerivative {b : ℝ} {p : ℂ[X]} (hp : StrictLeft b p)
    (n : ℕ) (hn : 0 < n) (hdeg : p.natDegree ≤ n) (α : ℂ) (hα : b ≤ α.re) :
    StrictLeft b (polarDerivative n α p) := by
  classical
  intro z hz
  have hpz := hp z hz
  have hr (r : p.roots) : (r : ℂ).re < b := by
    by_contra! hr
    exact hp _ hr (isRoot_of_mem_roots (Multiset.coe_mem (x := r))).eq_zero
  have hcard : Fintype.card p.roots ≤ n := by
    simpa using (card_roots' p).trans hdeg
  have hnonzero := polar_sum_ne_zero n hn hcard b (fun r : p.roots => (r : ℂ)) hr α z hα hz
  have hsum : (∑ r : p.roots, (z-(r : ℂ))⁻¹) =
      (p.roots.map fun r => 1 / (z-r)).sum := by
    simpa only [one_div, Finset.sum, Function.comp_def] using
      congrArg Multiset.sum (Multiset.map_univ_comp_coe p.roots (fun r : ℂ => (z-r)⁻¹))
  rw [hsum] at hnonzero
  have hderiv := (IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum hpz
  simp only [Laguerre.Appell.polarDerivative, eval_add, eval_mul, eval_sub, eval_C, eval_X]
  rw [hderiv]
  convert mul_ne_zero hpz hnonzero using 1
  ring

theorem coeff_polarDerivative (n k : ℕ) (α : ℂ) (p : ℂ[X]) :
    (polarDerivative n α p).coeff k =
      ((n : ℂ)-k) * p.coeff k + α * (k+1) * p.coeff (k+1) := by
  cases k with
  | zero => simp [polarDerivative, sub_mul, coeff_derivative]
  | succ k =>
    simp only [polarDerivative, sub_mul, coeff_add, coeff_sub, coeff_C_mul,
      coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring

/-- The leading term cancels at the specified degree bound. -/
theorem natDegree_polarDerivative_le {p : ℂ[X]} (n : ℕ) (hn : 0 < n)
    (hdeg : p.natDegree ≤ n) (α : ℂ) :
    (polarDerivative n α p).natDegree ≤ n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_polarDerivative]
  have hnext : p.coeff (k+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hnext, mul_zero, add_zero]
  rcases eq_or_lt_of_le (show n ≤ k by omega) with rfl | hlt
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt), mul_zero]

/-- The factorial-normalized apolar form. -/
def apolar (n : ℕ) (p q : ℂ[X]) : ℂ :=
  ∑ k ∈ range (n+1), (-1 : ℂ)^k * (k.factorial : ℂ) * ((n-k).factorial : ℂ) *
    p.coeff k * q.coeff (n-k)

/-- Multiplication in the second argument is adjoint to polar differentiation
in the first.  The degree hypothesis removes the endpoint term. -/
theorem apolar_mul_X_sub_C (n : ℕ) (p q : ℂ[X]) (α : ℂ) (hq : q.natDegree ≤ n) :
    apolar (n+1) p ((X-C α)*q) = apolar n (polarDerivative (n+1) α p) q := by
  let A (k : ℕ) := (-1 : ℂ)^k * (k.factorial : ℂ) * ((n+1-k).factorial : ℂ) * p.coeff k
  have hleft : apolar (n+1) p ((X-C α)*q) =
      (∑ k ∈ range (n+2), A k * (X*q).coeff (n+1-k)) -
        ∑ k ∈ range (n+2), A k * (α*q.coeff (n+1-k)) := by
    simp only [apolar, sub_mul, coeff_sub, coeff_C_mul, mul_sub, sum_sub_distrib]
    rfl
  rw [hleft]
  conv_lhs => lhs; rw [sum_range_succ]
  conv_lhs => rhs; rw [sum_range_succ']
  have hlast : A (n+1) * (X*q).coeff (n+1-(n+1)) = 0 := by simp
  have hfirst : A 0 * (α*q.coeff (n+1-0)) = 0 := by
    rw [Nat.sub_zero, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]
  rw [hlast, hfirst, add_zero, add_zero, ← sum_sub_distrib, apolar]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using hk
  have hsub : n+1-k = n-k+1 := by omega
  have hsub' : n+1-(k+1) = n-k := by omega
  rw [hsub, coeff_X_mul, coeff_polarDerivative]
  dsimp [A]
  rw [hsub, hsub', Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  push_cast
  rw [Nat.cast_sub hk']
  ring

/-- The half-plane form of Grace's apolar theorem, with strict separation
on one side and all multiplicities allowed. -/
theorem apolar_ne_zero_of_separated (n : ℕ) (b : ℝ) {p q : ℂ[X]}
    (hp : StrictLeft b p) (hdeg : p.natDegree ≤ n) (hq : q ≠ 0)
    (hqdeg : q.natDegree = n) (hroots : ∀ z : ℂ, q.IsRoot z → b ≤ z.re) :
    apolar n p q ≠ 0 := by
  induction n generalizing p q with
  | zero =>
    have hp0 : p.coeff 0 ≠ 0 := by
      have hpc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      have hpb := hp (b : ℂ) (by simp)
      rw [hpc, eval_C] at hpb
      exact hpb
    have hq0 : q.coeff 0 ≠ 0 := by
      intro he
      have hc := eq_C_of_natDegree_eq_zero hqdeg
      rw [he, C_0] at hc
      exact hq hc
    simpa [apolar] using mul_ne_zero hp0 hq0
  | succ n ih =>
    have hqpos : 0 < q.degree := by
      rw [degree_eq_natDegree hq, hqdeg]
      exact_mod_cast Nat.succ_pos n
    obtain ⟨α, hαroot⟩ := Complex.exists_root hqpos
    obtain ⟨q₁, hfactor⟩ := dvd_iff_isRoot.mpr hαroot
    have hq₁ : q₁ ≠ 0 := by
      intro he
      rw [he, mul_zero] at hfactor
      exact hq hfactor
    have hq₁deg : q₁.natDegree = n := by
      rw [hfactor, natDegree_mul (X_sub_C_ne_zero α) hq₁, natDegree_X_sub_C] at hqdeg
      omega
    rw [hfactor, apolar_mul_X_sub_C n p q₁ α hq₁deg.le]
    apply ih (hp.polarDerivative (n+1) (by omega) hdeg α (hroots α hαroot))
      (by simpa using natDegree_polarDerivative_le (n+1) (by omega) hdeg α) hq₁ hq₁deg
    intro z hz
    exact hroots z (hz.dvd ⟨X-C α, by rw [hfactor]; ring⟩)

/-- Finite Walsh convolution in the normalization of the manuscript. -/
def convolution {K : Type*} [Field K] (n : ℕ) (p q : K[X]) : K[X] :=
  ∑ k ∈ range (n+1),
    C (((n-k).factorial : K) / (n.factorial : K) * q.coeff (n-k)) *
      derivative^[k] p

private theorem coeff_comp_neg (q : ℂ[X]) (k : ℕ) :
    (q.comp (-X)).coeff k = q.coeff k * (-1 : ℂ)^k := by
  simpa using (comp_C_mul_X_coeff (p := q) (r := (-1 : ℂ)) (n := k))

private theorem taylor_coeff_mul_factorial (p : ℂ[X]) (z : ℂ) (k : ℕ) :
    (taylor z p).coeff k * (k.factorial : ℂ) = (derivative^[k] p).eval z := by
  rw [taylor_coeff, ← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul, mul_comm]

/-- Convolution is the apolar form of a translate and a reflection. -/
theorem apolar_taylor_comp_neg (n : ℕ) (p q : ℂ[X]) (z : ℂ) :
    apolar n (taylor z p) (q.comp (-X)) =
      (-1 : ℂ)^n * (n.factorial : ℂ) * (convolution n p q).eval z := by
  simp only [apolar, convolution, eval_finsetSum, eval_mul, eval_C, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have hs : (-1 : ℂ)^k * (-1 : ℂ)^(n-k) = (-1 : ℂ)^n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [coeff_comp_neg, ← taylor_coeff_mul_factorial]
  field_simp
  linear_combination (k.factorial : ℂ) * ((n-k).factorial : ℂ) *
    (taylor z p).coeff k * q.coeff (n-k) * hs

/-- Upper real-part bounds add under Walsh convolution.  The argument
uses only the finite apolar theorem proved above. -/
theorem convolution_realPart_le (n : ℕ) {p q : ℂ[X]} (a b : ℝ)
    (hdeg : p.natDegree ≤ n) (hq : q ≠ 0) (hqdeg : q.natDegree = n)
    (hp : ∀ z : ℂ, p.IsRoot z → z.re ≤ a)
    (hqr : ∀ z : ℂ, q.IsRoot z → z.re ≤ b)
    {z : ℂ} (hz : (convolution n p q).IsRoot z) : z.re ≤ a+b := by
  by_contra! hzpos
  have htranslate : StrictLeft (-b) (taylor z p) := by
    intro w hw he
    have hroot : p.IsRoot (w+z) := by simpa [taylor_apply, eval_comp] using he
    have hh := hp (w+z) hroot
    simp only [add_re] at hh
    linarith
  have hreflect : q.comp (-X) ≠ 0 := comp_neg_X_eq_zero_iff.not.mpr hq
  have hreflectDegree : (q.comp (-X)).natDegree = n := by
    simpa [natDegree_comp] using hqdeg
  have hreflectRoots (w : ℂ) (hw : (q.comp (-X)).IsRoot w) : -b ≤ w.re := by
    have hroot : q.IsRoot (-w) := by simpa [IsRoot.def, eval_comp] using hw
    have hh := hqr (-w) hroot
    simp only [neg_re] at hh
    linarith
  have he := apolar_ne_zero_of_separated n (-b) htranslate (by simpa using hdeg)
    hreflect hreflectDegree hreflectRoots
  rw [apolar_taylor_comp_neg, hz.eq_zero, mul_zero] at he
  exact he rfl

/-- In particular, convolution preserves the closed left half-plane. -/
theorem convolution_roots_left (n : ℕ) {p q : ℂ[X]}
    (hdeg : p.natDegree ≤ n) (hq : q ≠ 0) (hqdeg : q.natDegree = n)
    (hp : ∀ z : ℂ, p.IsRoot z → z.re ≤ 0)
    (hqr : ∀ z : ℂ, q.IsRoot z → z.re ≤ 0)
    {z : ℂ} (hz : (convolution n p q).IsRoot z) : z.re ≤ 0 := by
  simpa using convolution_realPart_le n 0 0 hdeg hq hqdeg hp hqr hz

private theorem iterate_derivative_comp_neg (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (p.comp (-X)) =
      C ((-1 : ℂ)^k) * (derivative^[k] p).comp (-X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp]
    simp only [derivative_X, Function.iterate_succ_apply', pow_succ,
      map_mul, map_neg, map_one]
    ring

/-- Reflection changes convolution by the expected leading-coefficient sign. -/
theorem convolution_comp_neg (n : ℕ) (p q : ℂ[X]) :
    convolution n (p.comp (-X)) (q.comp (-X)) =
      C ((-1 : ℂ)^n) * (convolution n p q).comp (-X) := by
  simp only [convolution, Polynomial.sum_comp, mul_comp, C_comp, mul_sum,
    coeff_comp_neg, iterate_derivative_comp_neg]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have hs : (-1 : ℂ)^(n-k) * (-1 : ℂ)^k = (-1 : ℂ)^n := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  simp only [← mul_assoc, ← C_mul]
  congr 1
  congr 1
  linear_combination (((n-k).factorial : ℂ) / (n.factorial : ℂ) * q.coeff (n-k)) * hs

/-- Lower real-part bounds also add under Walsh convolution. -/
theorem le_convolution_realPart (n : ℕ) {p q : ℂ[X]} (a b : ℝ)
    (hdeg : p.natDegree ≤ n) (hq : q ≠ 0) (hqdeg : q.natDegree = n)
    (hp : ∀ z : ℂ, p.IsRoot z → a ≤ z.re)
    (hqr : ∀ z : ℂ, q.IsRoot z → b ≤ z.re)
    {z : ℂ} (hz : (convolution n p q).IsRoot z) : a+b ≤ z.re := by
  have hpr (w : ℂ) (hw : (p.comp (-X)).IsRoot w) : w.re ≤ -a := by
    have hroot : p.IsRoot (-w) := by simpa [IsRoot.def, eval_comp] using hw
    have hh := hp (-w) hroot
    simp only [neg_re] at hh
    linarith
  have hqr' (w : ℂ) (hw : (q.comp (-X)).IsRoot w) : w.re ≤ -b := by
    have hroot : q.IsRoot (-w) := by simpa [IsRoot.def, eval_comp] using hw
    have hh := hqr (-w) hroot
    simp only [neg_re] at hh
    linarith
  have hzero : (convolution n (p.comp (-X)) (q.comp (-X))).IsRoot (-z) := by
    simp [IsRoot.def, convolution_comp_neg, eval_comp, hz.eq_zero]
  have hbound := convolution_realPart_le n (-a) (-b)
    (p := p.comp (-X)) (q := q.comp (-X)) (by simpa [natDegree_comp] using hdeg)
    (comp_neg_X_eq_zero_iff.not.mpr hq) (by simpa [natDegree_comp] using hqdeg)
    hpr hqr' hzero
  simp only [neg_re] at hbound
  linarith

/-- Real-part strips add under finite Walsh convolution. -/
theorem convolution_root_strip (n : ℕ) {p q : ℂ[X]} (a b r t : ℝ)
    (hdeg : p.natDegree ≤ n) (hq : q ≠ 0) (hqdeg : q.natDegree = n)
    (hp : ∀ z : ℂ, p.IsRoot z → |z.re-a| ≤ r)
    (hqr : ∀ z : ℂ, q.IsRoot z → |z.re-b| ≤ t)
    {z : ℂ} (hz : (convolution n p q).IsRoot z) : |z.re-(a+b)| ≤ r+t := by
  have hu := convolution_realPart_le n (a+r) (b+t) hdeg hq hqdeg
    (fun w hw => by have h := (abs_le.mp (hp w hw)).2; linarith)
    (fun w hw => by have h := (abs_le.mp (hqr w hw)).2; linarith) hz
  have hl := le_convolution_realPart n (a-r) (b-t) hdeg hq hqdeg
    (fun w hw => by have h := (abs_le.mp (hp w hw)).1; linarith)
    (fun w hw => by have h := (abs_le.mp (hqr w hw)).1; linarith) hz
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Laguerre.Appell
