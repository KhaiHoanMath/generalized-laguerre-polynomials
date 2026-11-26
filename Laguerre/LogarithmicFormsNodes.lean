import Laguerre.LogarithmicForms
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Multiplicatively independent nodes in a short interval

The weighted valuation vector of a positive integer has ℓ¹ norm equal to
its logarithm. The distance between two such vectors is the logarithm of
the product of the numerator and denominator of their reduced ratio.
In a short interval these vectors therefore form a separated set in their
own span. The volume packing bound gives the strengthened threshold
`5^(t-1)+1` in the independent-node lemma.
-/

namespace Laguerre
open Finset Real WithLp Module Submodule

private abbrev ValSpace (P : Finset ℕ) := PiLp 1 (fun _ : P => ℝ)

private noncomputable def valVector (P : Finset ℕ) (x : ℕ) : ValSpace P :=
  toLp 1 fun p => (x.factorization p : ℝ)*log (p:ℕ)

private theorem val_sum (P : Finset ℕ) (x : ℕ) (h : x.primeFactors ⊆ P) :
    (∑ p : P, (x.factorization p:ℝ)*log (p:ℕ)) = log x := by
  rw [Finset.sum_coe_sort P (fun p : ℕ => (x.factorization p:ℝ)*log p), Real.log_nat_eq_sum_factorization]
  symm
  apply sum_subset h
  intro p _ hp
  have h0 : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [h0]

private theorem val_norm (P : Finset ℕ) (x : ℕ) (h : x.primeFactors ⊆ P)
    (hp : ∀ p∈P, p.Prime) : ‖valVector P x‖=log x := by
  rw [PiLp.norm_eq_of_L1, ← val_sum P x h]
  apply sum_congr rfl
  intro p _
  change |(x.factorization (p:ℕ):ℝ)*log (p:ℕ)|=_
  apply abs_of_nonneg
  exact mul_nonneg (by positivity) (Real.log_nonneg
    (by exact_mod_cast (hp p p.property).one_le))

private theorem val_dist (P : Finset ℕ) (x y : ℕ) (hx : 0<x) (hy : 0<y)
    (hPx : x.primeFactors ⊆ P) (hPy : y.primeFactors ⊆ P) (hp : ∀ p∈P, p.Prime) :
    ‖valVector P x - valVector P y‖ = log x+log y-2*log (x.gcd y) := by
  have hg : (x.gcd y).primeFactors ⊆ P := by
    rw [Nat.primeFactors_gcd hx.ne' hy.ne']
    exact inter_subset_left.trans hPx
  rw [PiLp.norm_eq_of_L1, ← val_sum P x hPx, ← val_sum P y hPy, ← val_sum P _ hg,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  change |(x.factorization (p:ℕ):ℝ)*log (p:ℕ)-(y.factorization (p:ℕ):ℝ)*log (p:ℕ)|=_
  have hlog : 0 ≤ log (p:ℕ) := Real.log_nonneg
    (by exact_mod_cast (hp p p.property).one_le)
  rw [← sub_mul,abs_mul,abs_of_nonneg hlog,Nat.factorization_gcd hx.ne' hy.ne']
  simp only [Finsupp.inf_apply]
  rcases le_total (x.factorization (p:ℕ)) (y.factorization (p:ℕ)) with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    ring

/-- A separated finite family fits in a ball of its *own* linear span.
Its cardinality consequently depends only on the dimension of that span. -/
private theorem card_le_span_packing {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (f : ι→E) {R : ℝ} (hR : 0<R)
    (hnorm : ∀ i, ‖f i‖ ≤ 2*R) (hsep : ∀ i j, i≠j → R ≤ ‖f i-f j‖) :
    Fintype.card ι ≤ 5^finrank ℝ (span ℝ (Set.range f)) := by
  classical
  let W := span ℝ (Set.range f)
  let v : ι→W := fun i => ⟨f i, subset_span (Set.mem_range_self i)⟩
  let g : ι→W := fun i => R⁻¹ • v i
  have h1 (i : ι) : ‖g i‖≤2 := by
    change ‖R⁻¹ • v i‖≤2
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    change R⁻¹*‖f i‖≤2
    rw [inv_mul_eq_div,div_le_iff₀ hR]
    exact hnorm i
  have h2 (i j : ι) (hij : i≠j) : 1≤‖g i-g j‖ := by
    change 1≤‖R⁻¹ • v i-R⁻¹ • v j‖
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    change 1≤R⁻¹*‖f i-f j‖
    rw [inv_mul_eq_div,le_div_iff₀ hR,one_mul]
    exact hsep i j hij
  have hinj : Function.Injective g := by
    intro i j he
    by_contra hn
    have hh := h2 i j hn
    norm_num [he] at hh
  have hh := Besicovitch.card_le_of_separated (univ.image g)
    (fun _ hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact h1 i)
    (fun _ hx _ hy hne => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact h2 i j (fun he => hne (congrArg g he)))
  simpa [card_image_of_injective _ hinj] using hh

private theorem gcd_le_interval {s M x y : ℕ} (hx : s≤x) (hx' : x≤s+M)
    (hy : s≤y) (hy' : y≤s+M) (hne : x≠y) : x.gcd y ≤ M := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hd : x.gcd y ∣ y-x := Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y)
    have hh := Nat.le_of_dvd (by omega : 0<y-x) hd
    omega
  · have hd : x.gcd y ∣ x-y := Nat.dvd_sub (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
    have hh := Nat.le_of_dvd (by omega : 0<x-y) hd
    omega

private theorem val_independent_monoid {t : ℕ} {P : Finset ℕ} {z : Fin t→ℕ}
    (hz : ∀ i, 0<z i) (hli : LinearIndependent ℝ (valVector P ∘ z)) :
    ∀ c d : Fin t→ℕ, (∏ i, z i^c i)=(∏ i, z i^d i) → c=d := by
  classical
  intro c d he
  have hvec (a : Fin t→ℕ) :
      valVector P (∏ i, z i^a i)=∑ i, (a i:ℝ) • valVector P (z i) := by
    apply WithLp.ofLp_injective 1
    funext p
    have hsum := Nat.factorization_prod_apply (p:=(p:ℕ)) (S:=univ)
      (g:=fun i => z i^a i) (fun i _ => pow_ne_zero _ (hz i).ne')
    have hint : ((∏ i, z i^a i).factorization (p:ℕ):ℝ) =
        ∑ i, (a i:ℝ)*((z i).factorization (p:ℕ):ℝ) := by
      rw [hsum,Nat.cast_sum]
      simp [Nat.factorization_pow, Finsupp.smul_apply]
    change ((∏ i, z i^a i).factorization (p:ℕ):ℝ)*log (p:ℕ)=_
    rw [hint,Finset.sum_mul]
    simp [valVector, ← mul_assoc]
  have hv := congrArg (valVector P) he
  rw [hvec,hvec] at hv
  have hh := Fintype.linearIndependent_iffₛ.mp hli
    (fun i => (c i:ℝ)) (fun i => (d i:ℝ)) hv
  funext i
  exact_mod_cast hh i

/-- Strengthened independent-node lemma (paper, Lemma 4.1). More than
`5^(t-1)` distinct integers in this interval contain `t` multiplicatively
independent elements. Equality of two products forces equality of every
exponent, equivalently there is no nontrivial integral multiplicative relation. -/
theorem independent_nearby_nodes {s M t : ℕ} (hM : 0<M) (hs : 2*M^2<s)
    (Z : Finset ℕ) (hZ : ∀ z∈Z, s≤z ∧ z≤s+M) (hcard : 5^(t-1)<Z.card) :
    ∃ z : Fin t → ℕ, (∀ i,z i ∈ Z) ∧ Function.Injective z ∧
      ∀ c d : Fin t→ℕ, (∏ i,z i^c i)=(∏ i,z i^d i) → c=d := by
  classical
  let P := Z.biUnion Nat.primeFactors
  have hP (z : Z) : (z:ℕ).primeFactors ⊆ P := fun _ hp =>
    mem_biUnion.mpr ⟨z,z.property,hp⟩
  have hprime : ∀ p∈P, p.Prime := by
    intro p hp
    obtain ⟨z,_,hpz⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hpz
  let f : Z → ValSpace P := fun z => valVector P z
  let R := log (2*(s:ℝ))
  have hs1 : 1<s := by nlinarith [Nat.one_le_iff_ne_zero.mpr hM.ne']
  have hMle : M≤s := by nlinarith [sq_nonneg (M:ℤ)]
  have hs' : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hR : 0<R := Real.log_pos (by linarith [show (1:ℝ)<s by exact_mod_cast hs1])
  have hxpos (i : Z) : 0<(i:ℕ) := (by omega : 0<s).trans_le (hZ i i.property).1
  have hns (i : Z) : ‖f i‖≤2*R := by
    rw [show ‖f i‖=log (i:ℕ) from val_norm P _ (hP i) hprime]
    have hil := (hZ i i.property).2
    have hlog : log (i:ℕ) ≤ R := Real.log_le_log
      (by exact_mod_cast hxpos i) (by exact_mod_cast (by omega : (i:ℕ)≤2*s))
    linarith
  have hslog := Real.log_lt_log (show 0<(2:ℝ)*(M:ℝ)^2 by positivity)
    (show (2:ℝ)*(M:ℝ)^2<s by exact_mod_cast hs)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hslog
  have hss (i j : Z) (hij : i≠j) : R≤‖f i-f j‖ := by
    rw [show ‖f i-f j‖ = _ from val_dist P i j (hxpos i) (hxpos j) (hP i) (hP j) hprime]
    have hlogi := Real.log_le_log hs'
      (show (s:ℝ) ≤ (i:ℕ) by exact_mod_cast (hZ i i.property).1)
    have hlogj := Real.log_le_log hs'
      (show (s:ℝ) ≤ (j:ℕ) by exact_mod_cast (hZ j j.property).1)
    have hgcd := gcd_le_interval (hZ i i.property).1 (hZ i i.property).2
      (hZ j j.property).1 (hZ j j.property).2 (fun he => hij (Subtype.ext he))
    have hgpos := Nat.gcd_pos_of_pos_left (j:ℕ) (hxpos i)
    have hglog := Real.log_le_log
      (show (0:ℝ)<(i:ℕ).gcd (j:ℕ) by exact_mod_cast hgpos)
      (show ((i:ℕ).gcd (j:ℕ):ℝ)≤M by exact_mod_cast hgcd)
    dsimp [R]
    rw [Real.log_mul (by norm_num) hs'.ne']
    push_cast at hslog
    linarith
  let r := finrank ℝ (span ℝ (Set.range f))
  have hdim : t ≤ r := by
    have hp := card_le_span_packing f hR hns hss
    change Fintype.card Z ≤ 5^r at hp
    rw [Fintype.card_coe] at hp
    by_contra! ht
    have hsmall := Nat.pow_le_pow_right (by decide : 0<5) (by omega : r≤t-1)
    omega
  obtain ⟨v,hv,_,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range f)
  choose y hy using hv
  let z : Fin t→ℕ := fun i => y (Fin.castLE hdim i)
  have hil : LinearIndependent ℝ (valVector P ∘ z) := by
    have hfun : valVector P ∘ z=v ∘ Fin.castLE hdim := by
      funext i
      exact hy (Fin.castLE hdim i)
    rw [hfun]
    exact hli.comp _ (Fin.castLE_injective hdim)
  refine ⟨z,fun i => (y _).property, ?_, val_independent_monoid (fun i => hxpos _) hil⟩
  intro i j he
  apply hil.injective
  exact congrArg (valVector P) he

end Laguerre
