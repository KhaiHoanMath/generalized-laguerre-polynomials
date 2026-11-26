import Laguerre.LaguerreEnergy
import Mathlib.Algebra.Order.Star.Real

/-!
# Energy of a rational factor

The characteristic vector of a Galois-invariant root subset, after subtracting
its mean, gives a positive semidefinite matrix with zero row sums. Its trace
and its value on a prime packet are the variance and squared occupation
discrepancy used in the irreducibility argument.
-/

noncomputable section
namespace Laguerre.Energy

open Finset Polynomial Adelic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centered characteristic function of a finite subset. -/
def subsetCharge (A : Finset ι) (x : ℝ) (i : ι) : ℝ :=
  (if i ∈ A then 1 else 0) - x

/-- The positive rank-one form attached to a subset. -/
def chargeMatrix (A : Finset ι) (x : ℝ) : Matrix ι ι ℝ :=
  fun i j => subsetCharge A x i * subsetCharge A x j

theorem chargeMatrix_posSemidef (A : Finset ι) (x : ℝ) :
    (chargeMatrix A x).PosSemidef := by
  convert Matrix.posSemidef_vecMulVec_self_star (subsetCharge A x) using 1
  ext i j
  simp [chargeMatrix, Matrix.vecMulVec]

omit [Fintype ι] in
/-- The sum over a packet is its actual occupation minus its expected one. -/
theorem subsetCharge_sum (A C : Finset ι) (x : ℝ) :
    (∑ i ∈ C, subsetCharge A x i) = ((A ∩ C).card:ℝ) - x*C.card := by
  classical
  simp only [subsetCharge, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have he : (C.filter fun i => i ∈ A) = A ∩ C := by ext; simp [and_comm]
  rw [← sum_filter, he, sum_const, nsmul_eq_mul]
  ring

theorem subsetCharge_sum_univ (A : Finset ι) (x : ℝ) :
    (∑ i, subsetCharge A x i) = (A.card:ℝ) - x*Fintype.card ι := by
  simpa using subsetCharge_sum A univ x

theorem chargeMatrix_row_zero (A : Finset ι) (x : ℝ)
    (hm : (A.card:ℝ) = x*Fintype.card ι) (i : ι) :
    ∑ j, chargeMatrix A x i j = 0 := by
  simp only [chargeMatrix, ←mul_sum, subsetCharge_sum_univ, hm, sub_self, mul_zero]

/-- The trace is the total Bernoulli variance. -/
theorem chargeMatrix_trace (A : Finset ι) (x : ℝ)
    (hm : (A.card:ℝ) = x*Fintype.card ι) :
    (chargeMatrix A x).trace = Fintype.card ι*x*(1-x) := by
  classical
  have hterm (i : ι) : subsetCharge A x i * subsetCharge A x i =
      (if i ∈ A then (1:ℝ) else 0)*(1-2*x) + x^2 := by
    by_cases hi : i ∈ A <;> simp [subsetCharge, hi] <;> ring
  change (∑ i, subsetCharge A x i * subsetCharge A x i) = _
  simp_rw [hterm]
  rw [sum_add_distrib, ←sum_mul]
  have hsum : (∑ i : ι, if i ∈ A then (1:ℝ) else 0) = A.card := by simp
  rw [hsum, hm, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- The rank-one form reads the squared discrepancy on every packet. -/
theorem chargeMatrix_blockMass (A C : Finset ι) (x : ℝ) :
    blockMass (chargeMatrix A x) C = (((A ∩ C).card:ℝ)-x*C.card)^2 := by
  classical
  calc
    _ = (∑ i ∈ C, subsetCharge A x i) * (∑ j ∈ C, subsetCharge A x j) := by
      simp [blockMass, chargeMatrix, Finset.mul_sum, Finset.sum_mul, ite_and, mul_comm]
    _ = _ := by rw [subsetCharge_sum]; ring

omit [Fintype ι] in
theorem chargeMatrix_invariant (A : Finset ι) (x : ℝ) (σ : Equiv.Perm ι)
    (hA : ∀ i, σ i ∈ A ↔ i ∈ A) (i j : ι) :
    chargeMatrix A x (σ i) (σ j) = chargeMatrix A x i j := by
  classical
  simp only [chargeMatrix, subsetCharge, hA]

end Laguerre.Energy

namespace Laguerre.Adelic

open Finset Polynomial Energy

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- Positive integral parameters give a separable polynomial in every degree.
This proof uses the differential equation's simple-root criterion directly. -/
theorem laguerre_separable (n : ℕ) {s : ℕ} (hs : 0 < s) :
    (H n (s:ℚ)).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr
  intro z
  by_cases hz : aeval z (H n (s:ℚ)) ≠ 0
  · exact Or.inl hz
  · right
    have hz0 : aeval z (H n (s:ℚ)) = 0 := not_ne_iff.mp hz
    have hne : z ≠ 0 := by
      intro he
      rw [he, ← coeff_zero_eq_aeval_zero'] at hz0
      exact ((algebraMap ℚ ℂ).injective.ne (laguerre_constant_ne_zero n hs))
        (by simpa only [map_zero] using hz0)
    have hroot : (H n (s:ℂ)).IsRoot z := by
      simpa only [← eval_map_algebraMap, map_H, map_natCast, Polynomial.IsRoot] using hz0
    have hd := derivative_ne_zero_at_nonzero_root n (s:ℂ) hne hroot
    simpa only [← eval_map_algebraMap, ← Polynomial.derivative_map, map_H, map_natCast] using hd

/-- The root inclusion induced by divisibility of rational polynomials. -/
def factorRootEmbedding (f g : ℚ[X]) (hg : g ≠ 0) (hfg : f ∣ g) :
    f.rootSet E ↪ g.rootSet E where
  toFun a := ⟨a.val, (Polynomial.mem_rootSet_of_ne hg).mpr
    (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hfg
      (Polynomial.aeval_eq_zero_of_mem_rootSet a.property))⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : g.rootSet E => z.val) h)

/-- The roots selected by the factor, viewed inside the ambient root set. -/
def factorRootFinset (f g : ℚ[X]) (hg : g ≠ 0) (hfg : f ∣ g) : Finset (g.rootSet E) :=
  univ.map (factorRootEmbedding f g hg hfg)

@[simp] theorem mem_factorRootFinset (f g : ℚ[X]) (hg : g ≠ 0) (hfg : f ∣ g)
    (a : g.rootSet E) :
    a ∈ factorRootFinset f g hg hfg ↔ a.val ∈ f.rootSet E := by
  classical
  constructor
  · intro h
    obtain ⟨b,_,hb⟩ := mem_map.mp h
    have he : b.val = a.val := congrArg Subtype.val hb
    exact he ▸ b.property
  · intro h
    exact mem_map.mpr ⟨⟨a.val,h⟩,mem_univ _,rfl⟩

theorem factorRootFinset_card (f g : ℚ[X]) (hg : g ≠ 0) (hfg : f ∣ g)
    (hf : f.Separable) (hsplit : (f.map (algebraMap ℚ E)).Splits) :
    (factorRootFinset (E:=E) f g hg hfg).card = f.natDegree := by
  rw [factorRootFinset, card_map, card_univ]
  exact Polynomial.card_rootSet_eq_natDegree hf hsplit

/-- A filtered subset of the ambient roots counts the corresponding roots
of the factor, with multiplicity. Separability justifies replacing the
multiset by a finite set. -/
theorem factorRootFinset_filter_card (f g : ℚ[X]) (hg : g ≠ 0) (hfg : f ∣ g)
    (hf : f.Separable) (P : E → Prop) [DecidablePred P] :
    ((factorRootFinset (E:=E) f g hg hfg).filter fun a => P a.val).card =
      ((f.aroots E).filter P).card := by
  classical
  have hn : ((f.aroots E).filter P).Nodup := (Polynomial.nodup_roots hf.map).filter P
  rw [← Multiset.toFinset_card_of_nodup hn, Multiset.toFinset_filter]
  apply Finset.card_bij (fun a _ => a.val)
  · intro a ha
    obtain ⟨ha,hP⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨by
      simpa only [Polynomial.rootSet_def, Finset.mem_coe] using
        (mem_factorRootFinset f g hg hfg a).mp ha, hP⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro b hb
    obtain ⟨hb,hP⟩ := mem_filter.mp hb
    have hroot : b ∈ f.rootSet E := by
      simpa only [Polynomial.rootSet_def, Finset.mem_coe] using hb
    let a : g.rootSet E := factorRootEmbedding f g hg hfg ⟨b,hroot⟩
    refine ⟨a,mem_filter.mpr ⟨?_,hP⟩,rfl⟩
    exact (mem_factorRootFinset f g hg hfg a).mpr hroot

/-- The intersection form of the preceding count, used for prime packets. -/
theorem factorRootFinset_inter_card [DecidableEq E] (f g : ℚ[X]) (hg : g ≠ 0) (hfg : f ∣ g)
    (hf : f.Separable) (C : Finset (g.rootSet E)) (P : E → Prop) [DecidablePred P]
    (hC : ∀ a, a ∈ C ↔ P a.val) :
    (factorRootFinset (E:=E) f g hg hfg ∩ C).card = ((f.aroots E).filter P).card := by
  classical
  have he : factorRootFinset (E:=E) f g hg hfg ∩ C =
      (factorRootFinset (E:=E) f g hg hfg).filter fun a => P a.val := by
    ext a
    simp only [mem_inter, mem_filter, hC]
  rw [he]
  exact factorRootFinset_filter_card f g hg hfg hf P

theorem factorRootFinset_invariant (f g : ℚ[X]) (hg : g ≠ 0) (hfg : f ∣ g)
    (σ : E ≃ₐ[ℚ] E) (a : g.rootSet E) :
    permuteRoots g σ a ∈ factorRootFinset f g hg hfg ↔
      a ∈ factorRootFinset f g hg hfg := by
  rw [mem_factorRootFinset, mem_factorRootFinset]
  change σ a.val ∈ f.rootSet E ↔ a.val ∈ f.rootSet E
  constructor
  · intro h
    have hb : σ.symm (σ a.val) ∈ f.rootSet E := Polynomial.rootSet_mapsTo σ.symm.toAlgHom h
    simpa only [AlgEquiv.symm_apply_apply] using hb
  · intro h
    exact Polynomial.rootSet_mapsTo σ.toAlgHom h

/-- The matrix of the centered indicator of a rational factor's roots. -/
def factorChargeMatrix (n s : ℕ) (f : ℚ[X]) (hfg : f ∣ H n (s:ℚ)) :
    Matrix ((H n (s:ℚ)).rootSet E) ((H n (s:ℚ)).rootSet E) ℝ := by
  classical
  exact chargeMatrix (factorRootFinset f (H n (s:ℚ)) (monic_H n (s:ℚ)).ne_zero hfg)
    (f.natDegree / (n:ℝ))

/-- All matrix hypotheses for a rational factor are proved from divisibility.
The only field hypothesis is that the ambient Laguerre polynomial splits. -/
theorem factorChargeMatrix_data {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (f : ℚ[X]) (hfg : f ∣ H n (s:ℚ))
    (hsplit : ((H n (s:ℚ)).map (algebraMap ℚ E)).Splits) :
    let Q := factorChargeMatrix (E:=E) n s f hfg
    Q.PosSemidef ∧ (∀ a, ∑ b, Q a b = 0) ∧
      (∀ (σ : E ≃ₐ[ℚ] E) a b,
        Q (permuteRoots (H n (s:ℚ)) σ a) (permuteRoots (H n (s:ℚ)) σ b) = Q a b) ∧
      Q.trace = (n:ℝ)*(f.natDegree/(n:ℝ))*(1-f.natDegree/(n:ℝ)) := by
  classical
  let A := factorRootFinset (E:=E) f (H n (s:ℚ)) (monic_H n (s:ℚ)).ne_zero hfg
  let x : ℝ := f.natDegree/(n:ℝ)
  have hsep := laguerre_separable n hs
  have hfsep := hsep.of_dvd hfg
  have hfsplit := hsplit.of_dvd ((monic_H n (s:ℚ)).map (algebraMap ℚ E)).ne_zero
    (Polynomial.map_dvd (algebraMap ℚ E) hfg)
  have hA : A.card = f.natDegree := factorRootFinset_card f _ _ hfg hfsep hfsplit
  have hΩ : Fintype.card ((H n (s:ℚ)).rootSet E) = n := by
    simpa only [natDegree_H] using Polynomial.card_rootSet_eq_natDegree hsep hsplit
  have hm : (A.card:ℝ) = x * Fintype.card ((H n (s:ℚ)).rootSet E) := by
    rw [hA,hΩ]
    dsimp [x]
    exact (div_mul_cancel₀ _ (show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne')).symm
  change (chargeMatrix A x).PosSemidef ∧ _
  refine ⟨chargeMatrix_posSemidef A x, chargeMatrix_row_zero A x hm, ?_, ?_⟩
  · intro σ a b
    exact chargeMatrix_invariant A x (permuteRoots _ σ)
      (factorRootFinset_invariant f _ _ hfg σ) a b
  · change (chargeMatrix A x).trace = _
    rw [chargeMatrix_trace A x hm, hΩ]

/-- A nontrivial rational factor gives a strictly positive total variance.
The global energy is strictly less than three times this variance times
`log s`, with no prime-distribution estimate left as a hypothesis. -/
theorem factor_energy_budget [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (v : PrimeNorms E) {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (j : E →ₐ[ℚ] ℂ)
    (f : ℚ[X]) (hfg : f ∣ H n (s:ℚ)) (hd : 0 < f.natDegree) (hdn : f.natDegree < n)
    (hsplit : ((H n (s:ℚ)).map (algebraMap ℚ E)).Splits) :
    let Q := factorChargeMatrix (E:=E) n s f hfg
    let x : ℝ := f.natDegree/(n:ℝ)
    (∀ p, 0 ≤ weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p) ∧
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      (∀ p ∉ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p = 0) ∧
      (∑ p ∈ S, weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) Q p) <
        3*(n:ℝ)*x*(1-x)*Real.log s := by
  classical
  let Q := factorChargeMatrix (E:=E) n s f hfg
  let x : ℝ := f.natDegree/(n:ℝ)
  have hn0 : 0 < n := by omega
  have hs0 : 0 < s := by omega
  obtain ⟨hQ,hrow,hinv,htrace⟩ := factorChargeMatrix_data (E:=E) hn0 hs0 f hfg hsplit
  obtain ⟨hpos,S,hS,hout,hupper⟩ := laguerre_matrix_energy_budget v hn hs hu j Q hQ hrow hinv
  refine ⟨hpos,S,hS,hout,hupper.trans_lt ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hx0 : 0 < x := div_pos (by exact_mod_cast hd) hn'
  have hx1 : x < 1 := (div_lt_one hn').mpr (by exact_mod_cast hdn)
  have hτ : 0 < (n:ℝ)*x*(1-x) := by positivity
  have hlog : Real.log (n:ℝ) ≤ Real.log s :=
    Real.log_le_log hn' (by exact_mod_cast hs)
  have h40 : Real.log (40:ℝ) ≤ 39 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 40)]
  have hbudget : (1/2:ℝ)*Real.log s + (31/20:ℝ)*Real.log n + Real.log 40 <
      3*Real.log s := by linarith
  have hmul := mul_lt_mul_of_pos_left hbudget hτ
  change Q.trace * _ < _
  rw [htrace]
  dsimp only [x] at hmul
  nlinarith only [hmul]

end Laguerre.Adelic
