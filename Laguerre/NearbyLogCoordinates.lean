import Laguerre.BoundedCoordinates
import Laguerre.NearbyLogForms

/-!
# Quantitative coordinates for nearby logarithmic forms

The logarithmic basis is selected from the original positive integer
bases. A single integer denominator controls every coordinate, and the
determinant bound controls its numerator and denominator heights.
-/

noncomputable section
namespace Laguerre
open Finset Real Matrix
open scoped Classical

/-- Logarithmic factorization over any finite set containing the prime
support. -/
theorem log_nat_eq_sum_on_prime_superset (z : ℕ) (P : Finset ℕ)
    (hP : z.primeFactors ⊆ P) :
    Real.log z=∑p:P,((z.factorization p:ℕ):ℝ)*Real.log (p:ℕ) := by
  rw [Finset.sum_coe_sort P (fun p:ℕ=>(z.factorization p:ℝ)*Real.log p),
    Real.log_nat_eq_sum_factorization]
  apply sum_subset hP
  intro p _ hp
  have h0 : z.factorization p=0 := Finsupp.notMem_support_iff.mp hp
  simp [h0]

/-- Prime valuations have an elementary logarithmic bound. -/
theorem nat_factorization_log_two_le {z : ℕ} (hz : 0<z) (p : ℕ) :
    (z.factorization p:ℝ)*Real.log 2≤Real.log z := by
  by_cases hp : p.Prime
  · have hpow : 2^z.factorization p≤z :=
      (Nat.pow_le_pow_left hp.two_le _).trans (Nat.ordProj_le p hz.ne')
    have hcast : (2:ℝ)^z.factorization p≤z := by exact_mod_cast hpow
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hcast
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.cast_zero,zero_mul]
    exact Real.log_nonneg (by exact_mod_cast hz)

/-- Bounded prime valuations give a bounded common-denominator
coordinate system for real logarithms, with independent original bases. -/
theorem exists_bounded_nat_log_coordinates {ι : Type*} [Fintype ι]
    (z : ι→ℕ) (hz : ∀i,0<z i) {V : ℝ}
    (hval : ∀i p,((z i).factorization p:ℝ)≤V) :
    ∃ r : ℕ, ∃ a : Fin r→ι, Function.Injective a ∧ r≤Fintype.card ι ∧
      LinearIndependent ℚ (fun j=>Real.log (z (a j))) ∧
      ∃D:ℤ,∃c:ι→Fin r→ℤ,D≠0 ∧
        |(D:ℝ)|≤(r.factorial:ℝ)*V^r ∧
        (∀i j,|(c i j:ℝ)|≤(r.factorial:ℝ)*V^r) ∧
        ∀i,(D:ℝ)*Real.log (z i)=∑j,(c i j:ℝ)*Real.log (z (a j)) := by
  let P : Finset ℕ := univ.biUnion (fun i=>(z i).primeFactors)
  have hP (i:ι) : (z i).primeFactors⊆P :=
    Finset.subset_biUnion_of_mem (fun i=>(z i).primeFactors) (mem_univ i)
  let v : ι→P→ℤ := fun i p=>((z i).factorization p:ℤ)
  have hv : ∀i p,|(v i p:ℝ)|≤V := by
    intro i p
    change |((z i).factorization p:ℝ)|≤V
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hval i p
  obtain ⟨r,a,ha,hr,hind,D,c,hD,hDb,hcb,hrep⟩ :=
    exists_bounded_integer_coordinates v hv
  have hind' : LinearIndependent ℚ (fun j (p:P)=>((z (a j)).factorization p:ℚ)) := by
    simpa only [v,Int.cast_natCast] using hind
  have hlogs : LinearIndependent ℚ (fun j=>Real.log (z (a j))) := by
    apply log_linearIndependent_of_power_products (fun j=>z (a j)) (fun j=>hz (a j))
    intro e f hef
    have hvprod (b:Fin r→ℕ) (p:P) :
        ((∏j,z (a j)^b j).factorization p:ℚ)=
          ∑j,(b j:ℚ)*((z (a j)).factorization p:ℚ) := by
      rw [Nat.factorization_prod_apply (S:=univ)
        (fun j _=>pow_ne_zero _ (hz (a j)).ne'),Nat.cast_sum]
      simp [Nat.factorization_pow,Finsupp.smul_apply]
    have hsum : (∑j,(e j:ℚ) • (fun p:P=>((z (a j)).factorization p:ℚ)))=
        ∑j,(f j:ℚ) • (fun p:P=>((z (a j)).factorization p:ℚ)) := by
      funext p
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [←hvprod e p,←hvprod f p,hef]
    have hcoeff := Fintype.linearIndependent_iffₛ.mp hind' _ _ hsum
    funext j
    exact_mod_cast hcoeff j
  refine ⟨r,a,ha,hr,hlogs,D,c,hD,hDb,hcb,?_⟩
  intro i
  have hcoord (p:P) : (D:ℝ)*((z i).factorization p:ℝ)=
      ∑j,(c i j:ℝ)*((z (a j)).factorization p:ℝ) := by
    have h := hrep i p
    dsimp only [v] at h
    exact_mod_cast h
  simp_rw [log_nat_eq_sum_on_prime_superset (z i) P (hP i)]
  rw [Finset.mul_sum]
  simp_rw [←mul_assoc,hcoord,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [log_nat_eq_sum_on_prime_superset (z (a j)) P (hP (a j)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Passing an integer linear form through the common-denominator
coordinates preserves both an explicit coefficient height bound and
the exact represented real number. -/
theorem bounded_log_form_coordinates {ι : Type*} [Fintype ι] {r : ℕ}
    (z : ι→ℝ) (β : Fin r→ℝ) (D : ℤ) (c : ι→Fin r→ℤ)
    (hD : D≠0) {K B : ℝ} (hK : |(D:ℝ)|≤K) (hB : 1≤B)
    (hc : ∀i j,|(c i j:ℝ)|≤K)
    (hrep : ∀i,(D:ℝ)*z i=∑j,(c i j:ℝ)*β j)
    (b : ι→ℤ) (hb : (∑i,|(b i:ℝ)|)≤B) :
    ∃a:Fin r→ℚ,
      (∀j,|((a j).num:ℝ)|≤B*K ∧ ((a j).den:ℝ)≤B*K) ∧
      (∑i,(b i:ℝ)*z i)=∑j,(a j:ℝ)*β j := by
  let t : Fin r→ℤ := fun j=>∑i,b i*c i j
  let a : Fin r→ℚ := fun j=>(t j:ℚ)/(D:ℚ)
  have hK0 : 0≤K := (abs_nonneg _).trans hK
  have ht (j:Fin r) : |(t j:ℝ)|≤B*K := by
    calc
      _ = |∑i,(b i:ℝ)*(c i j:ℝ)| := by simp [t]
      _ ≤ ∑i,|(b i:ℝ)*(c i j:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑i,|(b i:ℝ)| * |(c i j:ℝ)| := by simp only [abs_mul]
      _ ≤ ∑i,|(b i:ℝ)| * K := Finset.sum_le_sum
        (fun i _=>mul_le_mul_of_nonneg_left (hc i j) (abs_nonneg _))
      _ = (∑i,|(b i:ℝ)|)*K := (Finset.sum_mul _ _ _).symm
      _ ≤ B*K := mul_le_mul_of_nonneg_right hb hK0
  refine ⟨a,fun j=>rational_height_div_le (t j) D hD (ht j)
    (hK.trans (by nlinarith only [hB,hK0])),?_⟩
  have hDR : (D:ℝ)≠0 := by exact_mod_cast hD
  apply (mul_left_cancel₀ hDR)
  rw [Finset.mul_sum,Finset.mul_sum]
  calc
    ∑i,(D:ℝ)*((b i:ℝ)*z i) = ∑i,(b i:ℝ)*((D:ℝ)*z i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑i,∑j,(b i:ℝ)*((c i j:ℝ)*β j) := by
      simp_rw [hrep,Finset.mul_sum]
    _ = ∑j,∑i,(b i:ℝ)*((c i j:ℝ)*β j) := Finset.sum_comm
    _ = ∑j,(D:ℝ)*((a j:ℝ)*β j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [a,Rat.cast_div,Rat.cast_intCast]
      rw [show (D:ℝ)*((t j:ℝ)/(D:ℝ)*β j)=(t j:ℝ)*β j by field_simp]
      simp only [t,Int.cast_sum,Int.cast_mul,Finset.sum_mul,mul_assoc]

end Laguerre
