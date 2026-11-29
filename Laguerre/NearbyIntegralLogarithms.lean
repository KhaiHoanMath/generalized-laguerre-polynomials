import Laguerre.IntegralSimultaneousLogarithms

/-!
# A common integer denominator for the actual nearby logarithmic forms

The coordinate construction uses one nonzero determinant to represent
every original logarithm. Keeping that determinant through the eight
forms gives an integral coefficient matrix with the original uniform
height bound. In the application this avoids the product of 33 rational
denominators used by the general matrix reduction.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- Integer linear forms retain the common denominator of their
coordinate system, with an explicit numerator bound. -/
theorem bounded_integral_log_form_coordinates {ι : Type*} [Fintype ι] {r : ℕ}
    (z : ι → ℝ) (β : Fin r → ℝ) (D : ℤ) (c : ι → Fin r → ℤ)
    {K B : ℝ} (hK : 0 ≤ K)
    (hc : ∀ i j, |(c i j : ℝ)| ≤ K)
    (hrep : ∀ i, (D : ℝ)*z i = ∑ j, (c i j : ℝ)*β j)
    (b : ι → ℤ) (hb : (∑ i, |(b i : ℝ)|) ≤ B) :
    ∃ t : Fin r → ℤ, (∀ j, |(t j : ℝ)| ≤ B*K) ∧
      (D : ℝ)*(∑ i, (b i : ℝ)*z i) = ∑ j, (t j : ℝ)*β j := by
  let t : Fin r → ℤ := fun j => ∑ i, b i*c i j
  refine ⟨t, ?_, ?_⟩
  · intro j
    calc
      _ = |∑ i, (b i : ℝ)*(c i j : ℝ)| := by simp [t]
      _ ≤ ∑ i, |(b i : ℝ)*(c i j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |(b i : ℝ)| * |(c i j : ℝ)| := by simp only [abs_mul]
      _ ≤ ∑ i, |(b i : ℝ)| * K := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_left (hc i j) (abs_nonneg _))
      _ = (∑ i, |(b i : ℝ)|)*K := (Finset.sum_mul _ _ _).symm
      _ ≤ B*K := mul_le_mul_of_nonneg_right hb hK
  · rw [Finset.mul_sum]
    calc
      ∑ i, (D : ℝ)*((b i : ℝ)*z i) = ∑ i, (b i : ℝ)*((D : ℝ)*z i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, ∑ j, (b i : ℝ)*((c i j : ℝ)*β j) := by
        simp_rw [hrep, Finset.mul_sum]
      _ = ∑ j, ∑ i, (b i : ℝ)*((c i j : ℝ)*β j) := Finset.sum_comm
      _ = ∑ j, (t j : ℝ)*β j := by
        simp only [t, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]

/-- The actual rank-nine-through-thirty-three data can be chosen with
one common nonzero integer denominator. Both that denominator and the
uncancelled integer numerators obey the original coefficient bound. -/
theorem WeightedNearbyPowerData.exists_simultaneousData_common_denominator
    {n s : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H)
    (hn : 3 ≤ n) (hs : 0 < s)
    (hL : 2*Real.log n ≤ Real.log s) (hH : H ≤ Real.log s) :
    ∃ S : NearbySimultaneousData W, 9 ≤ S.rank ∧
      ∃ D : ℤ, ∃ M : Fin 8 → Fin S.rank → ℤ,
        D ≠ 0 ∧ |(D : ℝ)| ≤ nearbyCoefficientHeight n s ∧
        (∀ i j, |(M i j : ℝ)| ≤ nearbyCoefficientHeight n s) ∧
        (∀ i j, (M i j : ℚ) = (D : ℚ)*S.coefficient i j) := by
  obtain ⟨r, a, ha, hr, hind, D, c, hD, hDb, hcb, hrep⟩ :=
    exists_bounded_nat_log_coordinates W.logBase (W.logBase_pos hs)
      (W.logBase_factorization_le hn hs hL hH)
  let J : ℝ := (r.factorial : ℝ)*(4*Real.log s)^r
  have hJ : 0 ≤ J := (abs_nonneg (D : ℝ)).trans hDb
  have hn1 : 1 ≤ n := by omega
  have h5n : (1 : ℝ) ≤ 5*n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hraw (i : Fin 8) := bounded_integral_log_form_coordinates
    (fun t => Real.log (W.logBase t)) (fun j => Real.log (W.logBase (a j)))
    D c hJ hcb hrep (W.logCoefficient i) (W.logCoefficient_mass_le hn1 i)
  choose M hM hMrep using hraw
  let b : Fin 8 → Fin r → ℚ := fun i j => (M i j : ℚ)/(D : ℚ)
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hscale (i j) : (M i j : ℚ) = (D : ℚ)*b i j := by
    dsimp only [b]
    field_simp
  have hrepr (i : Fin 8) : W.logForm i =
      ∑ j, (b i j : ℝ)*Real.log (W.logBase (a j)) := by
    apply mul_left_cancel₀ hDR
    rw [Finset.mul_sum, W.logForm_eq_original_sum, hMrep i]
    apply Finset.sum_congr rfl
    intro j _
    simp only [b, Rat.cast_div, Rat.cast_intCast]
    field_simp
  have hrow : LinearIndependent ℚ b := W.coefficient_rows_linearIndependent hs
    (fun j => Real.log (W.logBase (a j))) b
    (fun i => by simpa only [Rat.smul_def] using hrepr i)
  have hD5 : |(D : ℝ)| ≤ 5*(n : ℝ)*J :=
    hDb.trans (le_mul_of_one_le_left hJ h5n)
  have hb (i j) : |((b i j).num : ℝ)| ≤ 5*(n : ℝ)*J ∧
      ((b i j).den : ℝ) ≤ 5*(n : ℝ)*J :=
    rational_height_div_le (M i j) D hD (hM i j) hD5
  let e : Fin r → ℚ := fun j => (c (.inl ()) j : ℚ)/(D : ℚ)
  have href : Real.log (W.node 0) =
      ∑ j, (e j : ℝ)*Real.log (W.logBase (a j)) := by
    apply mul_left_cancel₀ hDR
    rw [Finset.mul_sum]
    calc
      _ = ∑ j, (c (.inl ()) j : ℝ)*Real.log (W.logBase (a j)) := hrep (.inl ())
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [e, Rat.cast_div, Rat.cast_intCast]
        field_simp
  let z : Fin 9 → Fin r → ℚ := Fin.cons e (fun i j => b i j+e j)
  have hz (i : Fin 9) : Real.log (W.node i) =
      ∑ j, (z i j : ℝ)*Real.log (W.logBase (a j)) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact href
    · simp only [z, Fin.cons_succ, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      have hh := hrepr i
      dsimp only [WeightedNearbyPowerData.logForm] at hh
      linarith only [hh, href]
  have hnode : LinearIndependent ℚ (fun i => Real.log (W.node i)) :=
    log_linearIndependent_of_power_products W.node
      (fun i => hs.trans_le (W.node_lower i)) W.independent
  have hzind : LinearIndependent ℚ z := by
    apply Fintype.linearIndependent_iff.mpr
    intro q hq i
    apply Fintype.linearIndependent_iff.mp hnode q ?_ i
    simp_rw [hz, Rat.smul_def, Finset.mul_sum, ← mul_assoc, ← Rat.cast_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul, ← Rat.cast_sum]
    have hj := congrFun hq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    rw [hj, Rat.cast_zero, zero_mul]
  have hrnine : 9 ≤ r := by
    have hh := hzind.fintype_card_le_finrank
    simpa only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] using hh
  have hr33 : r ≤ 33 := hr.trans W.logIndex_card_le
  let S : NearbySimultaneousData W := {
    rank := r
    rank_lower := by omega
    rank_upper := hr33
    basisIndex := a
    basisIndex_injective := ha
    basis_independent := hind
    coefficient := b
    coefficient_independent := hrow
    coefficient_height := fun i j => by simpa only [J, mul_assoc] using hb i j
    represents := hrepr }
  have hJB : 5*(n : ℝ)*J ≤ nearbyCoefficientHeight n s := by
    have hh := bounded_rank_factorial_height hr33
      (nearby_log_height_domain hn hs hL).2.1
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  exact ⟨S, hrnine, D, M, hD, hD5.trans hJB,
    fun i j => (hM i j).trans hJB, hscale⟩

/-- A common denominator bounded by `B` costs just one unit in the
simultaneous coefficient, because the root-height factor is at least one. -/
theorem simultaneous_bound_divide_common_denominator
    {K T B Ω q Λ : ℝ} (hT : 1 ≤ T) (hB : 1 ≤ B) (hΩ : 1 ≤ Ω)
    (hq : |q| ≤ B)
    (hsmall : Real.exp (-(K*T*Real.log (B*Ω))) < |q*Λ|) :
    Real.exp (-((K+1)*T*Real.log (B*Ω))) < |Λ| := by
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlogBΩ : Real.log B ≤ Real.log (B*Ω) :=
    Real.log_le_log hB0 (le_mul_of_one_le_right hB0.le hΩ)
  have hpay : Real.log B ≤ T*Real.log (B*Ω) :=
    hlogBΩ.trans (le_mul_of_one_le_left (hlogB.trans hlogBΩ) hT)
  by_contra! h
  rw [abs_mul] at hsmall
  have hupper : |q| * |Λ| ≤ B*Real.exp (-((K+1)*T*Real.log (B*Ω))) :=
    mul_le_mul hq h (abs_nonneg _) hB0.le
  have hexp : B*Real.exp (-((K+1)*T*Real.log (B*Ω))) ≤
      Real.exp (-(K*T*Real.log (B*Ω))) := by
    calc
      _ = Real.exp (Real.log B + -((K+1)*T*Real.log (B*Ω))) := by
        rw [Real.exp_add, Real.exp_log hB0]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hpay])
  exact (not_lt_of_ge (hupper.trans hexp)) hsmall

/-- For the actual nearby-node data, the integral-matrix input supplies
the weighted-powers estimate with coefficient `132·64000^8·(K+1)^8`.
The common determinant costs `K+1`, in place of the generic `33 K+33`. -/
theorem weightedNearbyPowerEstimate_of_integral
    {K : ℝ} (hK : 0 ≤ K) (hSL : IntegralNonsquareEightLogarithmEstimate K) :
    WeightedNearbyPowerEstimate := by
  refine ⟨132*64000^8*(K+1)^8, by positivity, ?_⟩
  intro n s H hn hs hL hH hHL W
  obtain ⟨D, hrnine, q, M, hq, hqb, hMb, hscale⟩ :=
    W.exists_simultaneousData_common_denominator hn hs hL hHL
  let a : Fin D.rank → ℕ := fun j => W.logBase (D.basisIndex j)
  let A : Fin D.rank → ℝ := fun j => W.logHeightCap (D.basisIndex j)
  let B : ℝ := nearbyCoefficientHeight n s
  have ha (j : Fin D.rank) : 0 < a j := W.logBase_pos hs (D.basisIndex j)
  have hA (j : Fin D.rank) : 2 ≤ A j := W.logHeightCap_ge_two hn hs hL hH _
  have hheight (j : Fin D.rank) : Real.log (a j : ℝ) ≤ A j :=
    W.logBase_le_heightCap hn hs hL _
  have hB : 4 ≤ B := nearbyCoefficientHeight_ge_four hn hs hL
  let u : ℚˣ := Units.mk0 (q : ℚ) (by exact_mod_cast hq)
  have hmat : (fun i j => (M i j : ℚ)) = fun i => u • D.coefficient i := by
    funext i j
    simpa only [u, Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul] using hscale i j
  have hrow : LinearIndependent ℚ (fun i j => (M i j : ℚ)) := by
    rw [hmat]
    exact D.coefficient_independent.units_smul (fun _ => u)
  obtain ⟨i, hi⟩ := hSL D.rank hrnine D.rank_upper a ha D.basis_independent
    M hrow A B hA hB hheight hMb
  have hform : (∑ j, (M i j : ℝ)*Real.log (a j : ℝ)) = (q : ℝ)*W.logForm i := by
    have hscaleR (j) : (M i j : ℝ) = (q : ℝ)*(D.coefficient i j : ℝ) := by
      exact_mod_cast hscale i j
    simp_rw [hscaleR, mul_assoc]
    rw [← Finset.mul_sum, ← D.represents i]
  rw [hform] at hi
  have hΩ4 : (4 : ℝ) ≤ D.omega := by
    calc
      (4 : ℝ) = (2 : ℝ)^2 := by norm_num
      _ ≤ (2 : ℝ)^D.rank := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ∏ _j : Fin D.rank, (2 : ℝ) := by simp
      _ ≤ D.omega := Finset.prod_le_prod (fun j _ => by norm_num) (fun j _ => hA j)
  have hΩ0 : 0 < D.omega := by linarith
  have hΩ1 : 1 ≤ D.omega := by linarith
  have hlogΩ1 : 1 ≤ Real.log D.omega :=
    (Real.le_log_iff_exp_le hΩ0).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hroot : 1 ≤ (D.omega*Real.log D.omega)^(1/(8 : ℝ)) :=
    Real.one_le_rpow (by nlinarith) (by norm_num)
  have hbound := simultaneous_bound_divide_common_denominator
    hroot (by linarith : 1 ≤ B) hΩ1 hqb hi
  have hraw := hbound.trans_le (W.logForm_small hs i).2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hlog := Real.log_lt_log (Real.exp_pos _) hraw
  rw [Real.log_exp, Real.log_div hn0.ne' hs0.ne'] at hlog
  have hlower : Real.log s-Real.log n ≤ (K+1)*
      (D.omega*Real.log D.omega)^(1/(8 : ℝ))*Real.log (B*D.omega) := by
    linarith only [hlog]
  obtain ⟨hu, hLs, -, -⟩ := nearby_log_height_domain hn hs hL
  have hT : 0 ≤ Real.log ((n : ℝ)*Real.log s) := Real.log_nonneg (by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith only [hn1, hLs])
  exact simultaneous_eight_weighted_inequality (by linarith) hT hΩ1 (by linarith)
    hL (D.omega_weighted_bound hn hs hL hH)
    (D.log_omega_bound hn hs hL hH hHL)
    (D.log_height_omega_bound hn hs hL hH hHL) hlower

end Laguerre
