import Laguerre.ProgressionSquareDeterminant
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval

/-!
# Counting shared factors of small square coefficients

Two bounded divided cofactors specify a family of lattice points. A
reference point in that family gives a bounded integral determinant and
a bounded quotient along each primitive determinant line. These four
coordinates determine the shared factor.
-/

namespace Laguerre
open Finset
open scoped Classical

/-- A finite exceptional-factor estimate for square progressions. No
primality assumption enters the lattice count. -/
theorem card_shared_square_factors_le {k A d U P J H : ℕ}
    (hA : 0<A) (hAd : A.Coprime d) (hP : 0<P)
    (hshort : d*k≤A) (hlarge : U*k<A)
    (hdetcut : 2*d*k*U≤J*P^2) (hlinecut : 2*U*k≤(H*P)^2)
    (I E : Finset ℕ) (hI : I⊆range k) (a x : ℕ→ℕ)
    (ha : ∀j∈I,0<a j) (hx : ∀j∈I,0<x j)
    (hsmall : ∀j∈I,a j≤U)
    (heq : ∀j∈I,A+d*j=a j*(x j)^2)
    (hEP : ∀p∈E,P≤p)
    (hshared : ∀p∈E,∃i∈I,∃j∈I,i<j ∧ p∣a i ∧ p∣a j) :
    E.card≤(U/P)^2*(2*J+1)*(H+1) := by
  by_cases hEn : E.Nonempty
  swap
  · simp only [not_nonempty_iff_eq_empty.mp hEn,card_empty,Nat.zero_le]
  obtain ⟨p₀,hp₀⟩ := hEn
  choose i hi j hj hij hpi hpj using fun p:E=>hshared p p.property
  let c : E→ℕ := fun p=>a (i p)/(p:ℕ)
  let c' : E→ℕ := fun p=>a (j p)/(p:ℕ)
  have hp0 (p:E) : 0<(p:ℕ) := hP.trans_le (hEP p p.property)
  have hc (p:E) : (p:ℕ)*c p=a (i p) := Nat.mul_div_cancel' (hpi p)
  have hc' (p:E) : (p:ℕ)*c' p=a (j p) := Nat.mul_div_cancel' (hpj p)
  have hcpos (p:E) : 0<c p :=
    Nat.div_pos (Nat.le_of_dvd (ha _ (hi p)) (hpi p)) (hp0 p)
  have hcpos' (p:E) : 0<c' p :=
    Nat.div_pos (Nat.le_of_dvd (ha _ (hj p)) (hpj p)) (hp0 p)
  have hcbound (p:E) : c p≤U/P := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    calc
      c p*P ≤ c p*(p:ℕ) := Nat.mul_le_mul_left _ (hEP p p.property)
      _ = a (i p) := by rw [Nat.mul_comm,hc p]
      _ ≤ U := hsmall _ (hi p)
  have hcbound' (p:E) : c' p≤U/P := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    calc
      c' p*P ≤ c' p*(p:ℕ) := Nat.mul_le_mul_left _ (hEP p p.property)
      _ = a (j p) := by rw [Nat.mul_comm,hc' p]
      _ ≤ U := hsmall _ (hj p)
  let ref (b b':ℕ) : E := if h:∃q:E,c q=b ∧ c' q=b' then
    Classical.choose h else ⟨p₀,hp₀⟩
  let r (p:E) := ref (c p) (c' p)
  have hr (p:E) : c (r p)=c p ∧ c' (r p)=c' p := by
    have hex : ∃q:E,c q=c p ∧ c' q=c' p := ⟨p,rfl,rfl⟩
    dsimp only [r,ref]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let det (p:E) : ℤ := (x (i (r p)):ℤ)*x (j p)-(x (j (r p)):ℤ)*x (i p)
  let quot (p:E) : ℕ := x (i p)/(x (i (r p))/(x (i (r p))).gcd (x (j (r p))))
  have hdet (p:E) : det p∈Icc (-(J:ℤ)) J := by
    have hb := square_progression_determinant_bound (U:=U) hA hshort
      (hEP (r p) (r p).property) (hEP p p.property)
      (hcpos (r p)) (hcpos' (r p))
      (by rw [hc]; exact hsmall _ (hi (r p)))
      (by rw [hc']; exact hsmall _ (hj (r p)))
      (by rw [(hr p).1,hc]; exact hsmall _ (hi p))
      (by rw [(hr p).2,hc']; exact hsmall _ (hj p))
      (by rw [hc]; exact heq _ (hi (r p)))
      (by rw [hc']; exact heq _ (hj (r p)))
      (by rw [(hr p).1,hc]; exact heq _ (hi p))
      (by rw [(hr p).2,hc']; exact heq _ (hj p))
      (mem_range.mp (hI (hi (r p)))) (mem_range.mp (hI (hj (r p))))
      (mem_range.mp (hI (hi p))) (mem_range.mp (hI (hj p)))
    have hcut : 2*((d:ℝ)*k)*U≤(J:ℝ)*P^2 := by
      exact_mod_cast (show 2*(d*k)*U≤J*P^2 by nlinarith only [hdetcut])
    have hb' : |(x (i (r p)):ℝ)*x (j p)-(x (j (r p)):ℝ)*x (i p)|≤J := by
      apply le_of_mul_le_mul_left (a:=(P:ℝ)^2) _ (by positivity)
      nlinarith only [hb,hcut]
    have hbz : |det p|≤(J:ℤ) := by
      dsimp only [det]
      exact_mod_cast hb'
    exact mem_Icc.mpr (abs_le.mp hbz)
  have hquot (p:E) : quot p≤H := by
    apply square_line_quotient_bound (U:=U) (k:=k) hA hP (hx _ (hi (r p)))
    · have hm := Nat.mul_le_mul_right ((x (i (r p)))^2) (hsmall _ (hi (r p)))
      have hv := heq _ (hi (r p))
      omega
    · have hb : P≤a (i p) := (hEP p p.property).trans
        (Nat.le_of_dvd (ha _ (hi p)) (hpi p))
      have hm := Nat.mul_le_mul_right ((x (i p))^2) hb
      have ht := Nat.mul_le_mul_left d (mem_range.mp (hI (hi p))).le
      have hv := heq _ (hi p)
      omega
    · have hd := shared_square_gcd_dvd_distance hAd
        (hpi (r p)) (hpj (r p)) (heq _ (hi (r p))) (heq _ (hj (r p)))
      have hdist := Nat.le_of_dvd (Nat.sub_pos_of_lt (hij (r p))) hd
      have hm := Nat.mul_le_mul_right (((x (i (r p))).gcd (x (j (r p))))^2)
        (hEP (r p) (r p).property)
      have hindex := mem_range.mp (hI (hj (r p)))
      omega
    · exact hlinecut
  let code : E→(Icc 1 (U/P))×(Icc 1 (U/P))×(Icc (-(J:ℤ)) J)×(Icc 0 H) :=
    fun p=>(⟨c p,mem_Icc.mpr ⟨hcpos p,hcbound p⟩⟩,
      ⟨c' p,mem_Icc.mpr ⟨hcpos' p,hcbound' p⟩⟩,
      ⟨det p,hdet p⟩,⟨quot p,mem_Icc.mpr ⟨Nat.zero_le _,hquot p⟩⟩)
  have hinj : Function.Injective code := by
    intro p q hecode
    have heqc : c p=c q := congrArg (fun z=>z.1.val) hecode
    have heqc' : c' p=c' q := congrArg (fun z=>z.2.1.val) hecode
    have hedet : det p=det q := congrArg (fun z=>z.2.2.1.val) hecode
    have hequot : quot p=quot q := congrArg (fun z=>z.2.2.2.val) hecode
    have her : r p=r q := by dsimp only [r]; rw [heqc,heqc']
    dsimp only [det] at hedet
    dsimp only [quot] at hequot
    rw [her] at hedet hequot
    have hroots := determinant_line_quotient_injective (hx _ (hi (r q))) hedet hequot
    have hindex := square_roots_distinct_small_cofactors hAd hlarge I hI a x
      hsmall heq (hi p) (hi q) hroots.1
    apply Subtype.ext
    apply Nat.mul_right_cancel (hcpos p)
    calc
      (p:ℕ)*c p = a (i p) := hc p
      _ = a (i q) := by rw [hindex]
      _ = (q:ℕ)*c q := (hc q).symm
      _ = (q:ℕ)*c p := by rw [heqc]
  have hcard := Fintype.card_le_of_injective code hinj
  have hIntCard : (Icc (-(J:ℤ)) J).card=2*J+1 := by rw [Int.card_Icc]; omega
  simpa only [Fintype.card_coe,Fintype.card_prod,hIntCard,Nat.card_Icc,
    Nat.add_sub_cancel,Nat.sub_zero,pow_two,Nat.mul_assoc] using hcard

end Laguerre
