import Laguerre.NearbyBlockExclusion
import Mathlib.RingTheory.Localization.Module

/-!
# Independence of the simultaneous nearby logarithmic forms

The natural-exponent notion of multiplicative independence already
proved for nearby nodes implies rational linear independence of their
logarithms. Subtracting the logarithm of one base node gives eight
independent forms. Consequently a change to any logarithmic basis
preserves the independence of the coefficient rows.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- Multiplicatively independent positive integers have rationally
linearly independent real logarithms. -/
theorem log_linearIndependent_of_power_products {ι : Type*} [Fintype ι]
    (z : ι→ℕ) (hz : ∀i,0<z i)
    (hind : ∀a b:ι→ℕ,(∏i,z i^a i)=(∏i,z i^b i)→a=b) :
    LinearIndependent ℚ (fun i=>Real.log (z i)) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let a : ι→ℕ := fun j=>(c j).toNat
  let b : ι→ℕ := fun j=>(-c j).toNat
  have hsplit (j:ι) : (a j:ℝ)-(b j:ℝ)=(c j:ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg (c j)
  have hlogs (e:ι→ℕ) :
      Real.log ((∏j,z j^e j:ℕ):ℝ)=∑j,(e j:ℝ)*Real.log (z j) := by
    rw [Nat.cast_prod,Real.log_prod]
    · simp only [Nat.cast_pow,Real.log_pow]
    · intro j _
      exact_mod_cast (pow_pos (hz j) (e j)).ne'
  have hsum : (∑j,(a j:ℝ)*Real.log (z j))=(∑j,(b j:ℝ)*Real.log (z j)) := by
    apply sub_eq_zero.mp
    rw [←sum_sub_distrib]
    simp_rw [←sub_mul,hsplit]
    simpa only [zsmul_eq_mul] using hc
  have hprod : (∏j,z j^a j)=(∏j,z j^b j) := by
    have heq : Real.log ((∏j,z j^a j:ℕ):ℝ)=Real.log ((∏j,z j^b j:ℕ):ℝ) := by
      rw [hlogs,hlogs,hsum]
    have hp (e:ι→ℕ) : (0:ℝ)<((∏j,z j^e j:ℕ):ℝ) := by
      exact_mod_cast Finset.prod_pos (fun j _=>pow_pos (hz j) (e j))
    exact_mod_cast Real.log_injOn_pos (hp a) (hp b) heq
  have heq := congrFun (hind a b hprod) i
  have hsplit' := Int.toNat_sub_toNat_neg (c i)
  change (c i).toNat=(-c i).toNat at heq
  rw [heq,sub_self] at hsplit'
  exact hsplit'.symm

/-- Differences from one fixed vector retain independence after that
vector is omitted from a finite linearly independent family. -/
theorem linearIndependent_fin_log_differences {m : ℕ} (v : Fin (m+1)→ℝ)
    (hv : LinearIndependent ℚ v) :
    LinearIndependent ℚ (fun i:Fin m=>v i.succ-v 0) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let d : Fin (m+1)→ℚ := Fin.cons (-(∑j,c j)) c
  have hd : (∑j,d j • v j)=0 := by
    rw [Fin.sum_univ_succ]
    simp only [d,Fin.cons_zero,Fin.cons_succ]
    rw [neg_smul]
    simp only [smul_sub,sum_sub_distrib,←sum_smul] at hc
    linarith only [hc]
  have heq := Fintype.linearIndependent_iff.mp hv d hd i.succ
  exact heq

/-- The eight logarithmic ratios attached to the arithmetic data. -/
def WeightedNearbyPowerData.logForm {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (i : Fin 8) : ℝ :=
  Real.log (W.node i.succ)-Real.log (W.node 0)

/-- Multiplicative independence gives the full rational rank required
by the simultaneous logarithmic-form theorem. -/
theorem WeightedNearbyPowerData.logForm_linearIndependent {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hs : 0<s) :
    LinearIndependent ℚ W.logForm :=
  linearIndependent_fin_log_differences (fun i=>Real.log (W.node i))
    (log_linearIndependent_of_power_products W.node
      (fun i=>hs.trans_le (W.node_lower i)) W.independent)

/-- Every expression of these forms in a common family of logarithmic
bases has independent coefficient rows. This remains true when the
family is reduced to a maximal independent subfamily. -/
theorem WeightedNearbyPowerData.coefficient_rows_linearIndependent {n s r : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hs : 0<s)
    (β : Fin r→ℝ) (a : Fin 8→Fin r→ℚ)
    (hrep : ∀i,W.logForm i=∑j,a i j • β j) :
    LinearIndependent ℚ a := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  apply Fintype.linearIndependent_iff.mp (W.logForm_linearIndependent hs) c ?_ i
  simp_rw [hrep,smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [←sum_smul]
  have hj := congrFun hc j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hj
  rw [hj,zero_smul]

/-- Exact expansion into the extracted power, cofactor, exceptional
prime, and reference-node logarithms. -/
theorem WeightedNearbyPowerData.logForm_eq {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (i : Fin 8) :
    W.logForm i=(W.width i:ℝ)*Real.log (W.root i)+Real.log (W.cofactor i)+
      ∑p∈W.primes i,(W.exponent i p:ℝ)*Real.log p-Real.log (W.node 0) := by
  have hd : (W.cofactor i:ℝ)≠0 := by exact_mod_cast (W.cofactor_pos i).ne'
  have hx : (W.root i:ℝ)≠0 := by exact_mod_cast (W.root_pos i).ne'
  have hp : ∀p∈W.primes i,(p:ℝ)^W.exponent i p≠0 := fun p hp=>
    pow_ne_zero _ (by exact_mod_cast (W.primes_prime i p hp).ne_zero)
  have heq := congrArg (fun z:ℕ=>Real.log (z:ℝ)) (W.factorization i)
  push_cast at heq
  rw [Real.log_mul (mul_ne_zero hd (pow_ne_zero _ hx)) (Finset.prod_ne_zero_iff.mpr hp),
    Real.log_mul hd (pow_ne_zero _ hx),Real.log_pow,Real.log_prod hp] at heq
  simp only [Real.log_pow] at heq
  rw [WeightedNearbyPowerData.logForm,heq]
  ring

/-- Each of the eight forms is nonzero and has the required elementary
short-interval upper bound. -/
theorem WeightedNearbyPowerData.logForm_small {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hs : 0<s) (i : Fin 8) :
    0 < |W.logForm i| ∧ |W.logForm i| ≤ (n:ℝ)/s := by
  have hs0 : (0:ℝ)<s := by exact_mod_cast hs
  have hsum : (0:ℝ)<(s:ℝ)+n := by positivity
  have hz0 (j:Fin 9) : (0:ℝ)<W.node j := by
    exact_mod_cast hs.trans_le (W.node_lower j)
  have hlo (j:Fin 9) : Real.log (s:ℝ)≤Real.log (W.node j) :=
    Real.log_le_log hs0 (by exact_mod_cast W.node_lower j)
  have hhi (j:Fin 9) : Real.log (W.node j)≤Real.log ((s:ℝ)+n) :=
    Real.log_le_log (hz0 j) (by exact_mod_cast W.node_upper j)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsum hs0)
  rw [Real.log_div hsum.ne' hs0.ne'] at hlog
  have hratio : ((s:ℝ)+n)/(s:ℝ)-1=(n:ℝ)/s := by field_simp; ring
  rw [hratio] at hlog
  refine ⟨abs_pos.mpr ((W.logForm_linearIndependent hs).ne_zero i),?_⟩
  rw [abs_le]
  dsimp [WeightedNearbyPowerData.logForm]
  constructor
  · linarith only [hlog,hlo i.succ,hhi 0]
  · linarith only [hlog,hhi i.succ,hlo 0]

end Laguerre
