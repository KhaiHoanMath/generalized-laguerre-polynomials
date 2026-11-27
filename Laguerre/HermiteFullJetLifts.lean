import Laguerre.HermiteOddJetMatrix

/-!
# Coarse integral lifts for the full odd jet matrix

The full map has at most `n^3` rows. With the proved common denominator
and integral matrix-entry bounds, the direct adjugate construction stays
below `exp(10*n^6*log n)`. Therefore the reduced matrix and triangular
reconstruction are unnecessary for a sixth-power logarithmic height
bound. Surjectivity remains an explicit hypothesis in this linear-algebra
step.
-/

namespace Laguerre.Interpolation
open Matrix Finset

theorem full_jet_integral_lift_height {n r : ℕ} (hn : 4≤n) (hr : r≤n^3)
    {q H : ℝ} (hq : |q|≤Real.exp (5*(n:ℝ)^3*Real.log n))
    (hH : 0≤H) (hHb : H≤Real.exp (8*(n:ℝ)^3*Real.log n)) :
    |q| * (r.factorial:ℝ)*H^r≤Real.exp (10*(n:ℝ)^6*Real.log n) := by
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog := Real.log_nonneg hn1
  have hrf : r.factorial≤(n^3)^r :=
    r.factorial_le_pow.trans (Nat.pow_le_pow_left hr r)
  have hfac : (r.factorial:ℝ)≤(Real.exp (3*Real.log n))^r := by
    rw [show (3:ℝ)=(3:ℕ) from rfl,Real.exp_nat_mul,Real.exp_log hn0]
    exact_mod_cast hrf
  have hmajor := mul_le_mul
    (mul_le_mul hq hfac (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (pow_le_pow_left₀ hH hHb r) (pow_nonneg hH r) (by positivity)
  apply hmajor.trans
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have hr' : (r:ℝ)≤(n:ℝ)^3 := by exact_mod_cast hr
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  have hpow : 4≤(n:ℝ)^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hn' 3
    norm_num at hh
    linarith
  have hnum : 5*(n:ℝ)^3+(r:ℝ)*3+(r:ℝ)*(8*(n:ℝ)^3)≤10*(n:ℝ)^6 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0≤(n:ℝ)^3 by positivity),
      mul_nonneg (show 0≤(n:ℝ)^3 by positivity) (sub_nonneg.mpr hpow)]
  nlinarith only [mul_le_mul_of_nonneg_right hnum hlog]

/-- Direct bounded lifts for a full rational jet matrix with at most
`n^3` rows. The required denominator and entry estimates have been
proved separately for the actual Hermite coefficient representatives. -/
theorem bounded_full_jet_lifts {n r m : ℕ} (hn : 4≤n) (hr : r≤n^3)
    (J : Matrix (Fin r) (Fin m) ℚ) (A : Matrix (Fin r) (Fin m) ℤ)
    (hJ : Function.Surjective J.mulVec)
    (hscale : ∀i j,(A i j:ℚ)=(hermiteJetDenominator n:ℚ)*J i j)
    (hA : ∀i j,|(A i j:ℝ)|≤Real.exp (8*(n:ℝ)^3*Real.log n)) :
    ∃(p : Fin r↪Fin m)(c : ℤ)(E : Matrix (Fin r) (Fin r) ℤ),
      c≠0 ∧ (∀i j,|(E i j:ℝ)|≤Real.exp (10*(n:ℝ)^6*Real.log n)) ∧
      ∀i j,(∑k,J i (p k)*(E k j:ℚ))=if i=j then (c:ℚ) else 0 := by
  have hq : (hermiteJetDenominator n:ℤ)≠0 := by
    exact_mod_cast (hermiteJetDenominator_pos n).ne'
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hlog := Real.log_nonneg hn1
  have hH : 1≤Real.exp (8*(n:ℝ)^3*Real.log n) :=
    Real.one_le_exp_iff.mpr (by positivity)
  obtain ⟨p,c,E,hc,hE,he⟩ := bounded_integral_jet_lifts J A
    (hermiteJetDenominator n:ℤ) hq hJ (by simpa using hscale) hH hA
  refine ⟨p,c,E,hc,?_,he⟩
  intro i j
  apply (hE i j).2.trans
  apply full_jet_integral_lift_height hn hr
  · simpa only [Int.cast_natCast,abs_of_nonneg
      (show (0:ℝ)≤(hermiteJetDenominator n:ℝ) by positivity)] using
      hermiteJetDenominator_le_exp (show 2≤n by omega)
  · positivity
  · exact le_rfl

/-- The selected-column lift extended to the entire monomial array.
The extra factor from the finite sum fits inside one further unit of
the sixth-power exponential budget. -/
theorem bounded_full_jet_lifts_all_columns {n r m : ℕ} (hn : 4≤n) (hr : r≤n^3)
    (J : Matrix (Fin r) (Fin m) ℚ) (A : Matrix (Fin r) (Fin m) ℤ)
    (hJ : Function.Surjective J.mulVec)
    (hscale : ∀i j,(A i j:ℚ)=(hermiteJetDenominator n:ℚ)*J i j)
    (hA : ∀i j,|(A i j:ℝ)|≤Real.exp (8*(n:ℝ)^3*Real.log n)) :
    ∃(c : ℤ)(V : Matrix (Fin m) (Fin r) ℤ),c≠0 ∧
      (∀i j,|(V i j:ℝ)|≤Real.exp (11*(n:ℝ)^6*Real.log n)) ∧
      ∀i j,(∑k,J i k*(V k j:ℚ))=if i=j then (c:ℚ) else 0 := by
  classical
  obtain ⟨p,c,E,hc,hE,he⟩ := bounded_full_jet_lifts hn hr J A hJ hscale hA
  let V : Matrix (Fin m) (Fin r) ℤ := fun i j => ∑k,if p k=i then E k j else 0
  refine ⟨c,V,hc,?_,?_⟩
  · intro i j
    have hsum : |(V i j:ℝ)|≤(r:ℝ)*Real.exp (10*(n:ℝ)^6*Real.log n) := by
      calc
        _ = |∑k : Fin r,if p k=i then (E k j:ℝ) else 0| := by simp [V]
        _ ≤ ∑k : Fin r,|if p k=i then (E k j:ℝ) else 0| := abs_sum_le_sum_abs _ _
        _ ≤ ∑_k : Fin r,Real.exp (10*(n:ℝ)^6*Real.log n) := by
          apply sum_le_sum
          intro k hk
          split_ifs
          · exact hE k j
          · simpa using (Real.exp_pos _).le
        _ = _ := by simp
    apply hsum.trans
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hr' : (r:ℝ)≤(n:ℝ)^3 := by exact_mod_cast hr
    have h3 : 3≤n^6 := by
      have hh := Nat.pow_le_pow_left hn 6
      norm_num at hh
      omega
    have hrb : (r:ℝ)≤Real.exp ((n:ℝ)^6*Real.log n) := by
      calc
        _ ≤ (n:ℝ)^3 := hr'
        _ ≤ (n:ℝ)^(n^6) := pow_le_pow_right₀ hn1 h3
        _ = _ := by rw [show (n:ℝ)^6=((n^6:ℕ):ℝ) by push_cast; rfl,
          Real.exp_nat_mul,Real.exp_log hn0]
    apply (mul_le_mul_of_nonneg_right hrb (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add]
    congr 1
    ring
  · intro i j
    calc
      _ = ∑k : Fin m,∑a : Fin r,if p a=k then J i k*(E a j:ℚ) else 0 := by
        simp only [V,Int.cast_sum,apply_ite,Int.cast_zero,Finset.mul_sum,mul_zero]
      _ = ∑a : Fin r,J i (p a)*(E a j:ℚ) := by
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro a ha
        simp
      _ = _ := he i j

/-- The full-column lift is independent of the finite indexing types.
This version applies directly to the product indices of the full
Hermite jet matrix. -/
theorem bounded_full_jet_lifts_fintype {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] (hn : 4≤n) (hr : Fintype.card ι≤n^3)
    (J : Matrix ι κ ℚ) (A : Matrix ι κ ℤ)
    (hJ : Function.Surjective J.mulVec)
    (hscale : ∀i j,(A i j:ℚ)=(hermiteJetDenominator n:ℚ)*J i j)
    (hA : ∀i j,|(A i j:ℝ)|≤Real.exp (8*(n:ℝ)^3*Real.log n)) :
    ∃(c : ℤ)(V : Matrix κ ι ℤ),c≠0 ∧
      (∀i j,|(V i j:ℝ)|≤Real.exp (11*(n:ℝ)^6*Real.log n)) ∧
      ∀i j,A.mulVec (fun k => V k j) i=
        if i=j then (hermiteJetDenominator n:ℤ)*c else 0 := by
  classical
  let er := (Fintype.equivFin ι).symm
  let ec := (Fintype.equivFin κ).symm
  let J' := J.submatrix er ec
  let A' := A.submatrix er ec
  have hJ' : Function.Surjective J'.mulVec := by
    intro y
    obtain ⟨x,hx⟩ := hJ (y ∘ er.symm)
    refine ⟨x ∘ ec,?_⟩
    dsimp [J']
    rw [Matrix.submatrix_mulVec_equiv]
    simpa [Function.comp_def] using congrArg (fun a => a ∘ er) hx
  obtain ⟨c,V,hc,hV,he⟩ := bounded_full_jet_lifts_all_columns hn hr J' A' hJ'
    (fun i j => hscale (er i) (ec j)) (fun i j => hA (er i) (ec j))
  refine ⟨c,fun k i => V (ec.symm k) (er.symm i),hc,
    (fun i j => hV (ec.symm i) (er.symm j)),?_⟩
  intro i j
  have he' : (∑k : κ,J i k*(V (ec.symm k) (er.symm j):ℚ))=
      if i=j then (c:ℚ) else 0 := by
    have h := he (er.symm i) (er.symm j)
    dsimp [J',Matrix.submatrix] at h
    have h' : (∑k,J i (ec k)*(V k (er.symm j):ℚ))=
        if i=j then (c:ℚ) else 0 := by simpa using h
    calc
      _ = ∑k,J i (ec k)*(V k (er.symm j):ℚ) := by
        simpa using (ec.bijective.sum_comp
          (fun k : κ => J i k*(V (ec.symm k) (er.symm j):ℚ))).symm
      _ = _ := h'
  have hq := congrArg (fun a : ℚ => (hermiteJetDenominator n:ℚ)*a) he'
  have hmul : ((A.mulVec (fun k => V (ec.symm k) (er.symm j)) i):ℚ)=
      (hermiteJetDenominator n:ℚ)*
        (∑k : κ,J i k*(V (ec.symm k) (er.symm j):ℚ)) := by
    simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,hscale,Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    ring
  rw [←hmul] at hq
  simp only [mul_ite,mul_zero] at hq
  exact_mod_cast hq

end Laguerre.Interpolation
