import Laguerre.SlabDescentBounds
import Laguerre.SlabTorusParameters

/-!
# The actual initial integral polynomial for scalar descent

The reduced-index Siegel construction supplies a nonzero integral polynomial,
with zero additive degree, the required coefficient mass, and complete jets
on the initial integer grid. Its pairwise phase diameter is twice the width
of the original signed slab. All statements refer to the literal polynomial,
and its jets may be recentered at any later chosen anchor.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

/-- The initial translated coordinate degrees have weighted cost at
most `L`, even after the translation from signed to natural exponents. -/
theorem initial_prime_degree_weight {p : ℕ} (hp : p.Prime) {L : ℝ} (hL : 0≤L) :
    ((2*⌊L/(2*Real.log p)⌋₊ : ℕ) : ℝ)*Real.log p≤L := by
  have hl : 0<Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hf := Nat.floor_le (div_nonneg hL (by positivity : 0≤2*Real.log p))
  have hm := mul_le_mul_of_nonneg_right hf (show 0≤2*Real.log p by positivity)
  have he : L/(2*Real.log p)*(2*Real.log p)=L := div_mul_cancel₀ _ (by positivity)
  rw [he] at hm
  push_cast
  nlinarith only [hm]

theorem initial_prime_degree_le {p L : ℕ} (hp : p.Prime) :
    2*⌊(L : ℝ)/(2*Real.log p)⌋₊≤2*L := by
  have hlog2 : (1 : ℝ)/2<Real.log 2 := by
    have hh := Real.lt_log_one_add_of_pos (x:=(1 : ℝ)) (by norm_num)
    norm_num at hh
    linarith
  have hl : Real.log 2≤Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hf : (⌊(L : ℝ)/(2*Real.log p)⌋₊ : ℝ)≤L :=
    (Nat.floor_le (by positivity)).trans (div_le_self (Nat.cast_nonneg L) (by linarith))
  have hn : ⌊(L : ℝ)/(2*Real.log p)⌋₊≤L := by exact_mod_cast hf
  omega

theorem dyadic_coordinate_weight {M s : ℕ} {A L : ℝ} (hA : 0≤A)
    (hM : (M : ℝ)*A≤L) : ((M/2^s : ℕ) : ℝ)*A≤L/(2 : ℝ)^s := by
  calc
    _ ≤ ((M : ℝ)/(2 : ℝ)^s)*A := by
      apply mul_le_mul_of_nonneg_right _ hA
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        (Nat.cast_div_le (m:=M) (n:=2^s) (α:=ℝ))
    _ = ((M : ℝ)*A)/(2 : ℝ)^s := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hM (by positivity)

theorem dyadic_slab_phase_budget (L b : ℝ) (hb : 0<b) (r s : ℕ) :
    b^r*((2*(L/b^r))/(2 : ℝ)^s)=2*(L/(2 : ℝ)^s) := by
  field_simp

theorem slabPolynomial_support_exists {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (M : Fin r → ℕ) (z : CoefficientIndex D S → ℤ)
    (u : Fin (r+1) →₀ ℕ) (hu : u∈(slabPolynomial M z).support) :
    ∃ lm : CoefficientIndex D S,shiftedExponent M lm=u := by
  have hh := MvPolynomial.support_sum hu
  obtain ⟨lm,_,hlm⟩ := Finset.mem_biUnion.mp hh
  exact ⟨lm,(Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hlm)).symm⟩

theorem slabPolynomial_phase_diameter {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (M : Fin r → ℕ) (hS : ∀ v∈S,∀ i,|v i|≤(M i : ℤ))
    (z : CoefficientIndex D S → ℤ) (ℓ : Fin r → ℂ) {E : ℝ}
    (hphase : ∀ v∈S,‖∑ i,(v i : ℂ)*ℓ i‖≤E)
    (u : Fin (r+1) →₀ ℕ) (hu : u∈(slabPolynomial M z).support)
    (v : Fin (r+1) →₀ ℕ) (hv : v∈(slabPolynomial M z).support) :
    ‖∑ j,((u j.succ : ℂ)-(v j.succ : ℂ))*ℓ j‖≤2*E := by
  obtain ⟨lm,rfl⟩ := slabPolynomial_support_exists M z u hu
  obtain ⟨μ,rfl⟩ := slabPolynomial_support_exists M z v hv
  simp_rw [shiftedExponent_succ_cast M hS,add_sub_add_right_eq_sub,sub_mul]
  rw [Finset.sum_sub_distrib]
  exact (norm_sub_le _ _).trans (by linarith [hphase lm.2 lm.2.2,hphase μ.2 μ.2.2])

/-- Exact initial mixed jets survive arbitrary recentering. -/
theorem slab_initial_centeredJets {r X T : ℕ} {S : Finset (Fin r → ℤ)}
    (p M : Fin r → ℕ) (hp : ∀ i,0<p i)
    (hS : ∀ v∈S,∀ i,|v i|≤(M i : ℤ))
    (c : Fin (r-1) → Fin r → ℤ) (z : CoefficientIndex 0 S → ℤ)
    (hker : ∀ e : Work.BW.AuxEqnIdx r X T,
      ∑ lm,derivativeRow p (fun j=>integerEulerValue (c j)) e lm*(z lm : ℚ)=0)
    (a : Fin (r+1) →₀ ℕ) (x : ℤ) (hx : |x|≤(X : ℤ))
    (t₀ : ℕ) (t : Fin (r-1) → ℕ) (ht : t₀+∑ j,t j≤T) :
    centeredMixedFunction (fun i=>(Real.log (p i) : ℂ))
      (anchoredCoefficients (slabPolynomial M z) a)
      (fun j=>integerEulerValue (c j)) t₀ t (x : ℂ)=0 := by
  have hpure : (slabPolynomial M z).degreeOf 0=0 := by
    have h := degreeOf_slabPolynomial_le M hS z 0
    simpa only [Fin.cons_zero,Nat.le_zero] using h
  apply anchored_centeredJets_of_eulerJets _ hpure a _ c (x : ℂ) T _ t₀ t ht
  intro u hu
  let e : Work.BW.AuxEqnIdx r X T :=
    ⟨⟨x,Finset.mem_Icc.mpr (abs_le.mp hx)⟩,⟨(0,u),by simpa using hu⟩⟩
  have h := fAt_applyDer_eq_zero_of_kernel p M hp hS c z hker e
  rw [applyDer_eq_applyEulerDerivatives] at h
  exact h

/-- The pure torus polynomial needed to start every scalar descent is
constructed, including its initial zeros and all quantitative state fields. -/
theorem exists_prime_torus_descent_state {r X T : ℕ} (hr : 2≤r)
    (b : ℝ) (hb : 1≤b) (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime)
    (c : Fin (r-1) → Fin r → ℤ) {L X0 G : ℝ}
    (hL : 1≤L) (hX0 : 1≤X0) (hG : 1≤G)
    (hX : (X : ℝ)≤2*X0) (hT : (T : ℝ)≤10*((r : ℝ)+2)*L)
    (hlogG : Real.log G≤X0/100) (hlogL : Real.log (2*L+1)≤X0/100)
    (hγ : ∀ v : Fin r → ℤ,(∀ i,|(v i : ℝ)|≤L/(2*Real.log (p i))) →
      ∀ j,|(integerEulerValue (c j) v : ℝ)|≤G)
    (hscale : (512*b)^r*(∏ i,Real.log (p i))*X0≤L) :
    ∃ S : DescentState r (fun i=>(Real.log (p i) : ℂ))
      (fun i=>2*⌊L/(2*Real.log (p i))⌋₊) (2*(L/b^r)) (3*(r : ℝ)*L*X0),
      ∀ a : Fin (r+1) →₀ ℕ,∀ x : ℤ,|x|≤(X : ℤ) →
      ∀ t₀ : ℕ,∀ t : Fin (r-1) → ℕ,t₀+∑ j,t j≤T →
      centeredMixedFunction (fun i=>(Real.log (p i) : ℂ))
        (anchoredCoefficients S.polynomial a)
        (fun j=>integerEulerValue (c j)) t₀ t (x : ℂ)=0 := by
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hlog (i : Fin r) : 0<Real.log (p i) :=
    Real.log_pos (by exact_mod_cast (hp i).one_lt)
  obtain ⟨U,hU0,hUb,hUphase,hUcard,z,hz,hprim,hker,hzbound⟩ :=
    exists_prime_torus_slab_auxiliary_base b hb p hp (fun j=>integerEulerValue (c j))
      hL0 hG hγ (torus_initial_dimension_bound hr hL hX0 hb
        (Finset.prod_nonneg (fun i _=>(hlog i).le)) hX hT hscale)
  let M : Fin r → ℕ := fun i=>⌊L/(2*Real.log (p i))⌋₊
  have hM (v : Fin r → ℤ) (hv : v∈U) (i : Fin r) : |v i|≤(M i : ℤ) :=
    integer_abs_le_nat_floor (v i) (hUb v hv i)
  have hpure : (slabPolynomial M z).degreeOf 0=0 := by
    have h := degreeOf_slabPolynomial_le M hM z 0
    simpa only [Fin.cons_zero,Nat.le_zero] using h
  have hphase (v : Fin r → ℤ) (hv : v∈U) :
      ‖∑ i,(v i : ℂ)*(Real.log (p i) : ℂ)‖≤L/b^r := by
    have he : (∑ i,(v i : ℂ)*(Real.log (p i) : ℂ))=
        ((∑ i,(v i : ℝ)*Real.log (p i) : ℝ) : ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact (hUphase v hv).le
  let S : DescentState r (fun i=>(Real.log (p i) : ℂ))
      (fun i=>2*M i) (2*(L/b^r)) (3*(r : ℝ)*L*X0) := {
    polynomial := slabPolynomial M z
    nonzero := slabPolynomial_ne_zero M hM hz
    pure := hpure
    degrees := fun i=>by simpa only [Fin.cons_succ] using
      degreeOf_slabPolynomial_le M hM z i.succ
    diameter := slabPolynomial_phase_diameter M hM z _ hphase
    mass := coefficientMass_torus_slab_le_three hr U hU0 p M hp hL hX0 hb hG
      hX hT hlogG hlogL hUb z hzbound }
  refine ⟨S,?_⟩
  exact slab_initial_centeredJets p M (fun i=>(hp i).pos) hM c z hker

end Laguerre.Slab
