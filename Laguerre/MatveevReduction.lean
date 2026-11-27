import Laguerre.MatveevElementary

/-!
# Exact reduction of the rational Matveev input

Zero coefficients and unit bases can be deleted. Families with at most
one surviving term, or with no cancellation, satisfy the estimate by
the elementary logarithmic gap argument. Consequently the original
universal estimate is equivalent to its restriction to at least two
nonzero, nonunit terms with genuine cancellation. This is a domain
reduction, not a proof of the remaining transcendence estimate.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- The exact nondegenerate, cancelling part of the rational Matveev
estimate. The coefficient and height constants are unchanged. -/
def MatveevNondegenerateEstimate : Prop :=
  ∀(ι:Type) [Fintype ι],2≤Fintype.card ι→
    ∀(a b:ι→ℕ) (c:ι→ℤ) (A:ι→ℝ) (B:ℝ),
    (∀i,0<a i)→(∀i,0<b i)→(∀i,c i≠0)→(∀i,a i≠b i)→
    (∀i,Real.log (a i)≤A i ∧ Real.log (b i)≤A i ∧ (4/25:ℝ)≤A i)→
    1≤B→(∀i,|(c i:ℝ)|≤B)→
    let Λ:=∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i))
    Λ≠0→|Λ|<∑i,|(c i:ℝ)*(Real.log (a i)-Real.log (b i))|→
    -((2:ℝ)^(6*Fintype.card ι+20)*(∏i,A i)*(1+Real.log B))<Real.log |Λ|

/-- The restricted input is an immediate consequence of the original
statement; no theorem constant has been changed. -/
theorem MatveevRationalEstimate.nondegenerate (h:MatveevRationalEstimate) :
    MatveevNondegenerateEstimate := by
  intro ι _ _ a b c A B ha hb _ _ hA hB hc
  dsimp only
  intro hne _
  exact h ι a b c A B ha hb hA hB hc hne

/-- Removing all zero summands and using the elementary cases recovers
the original universal estimate from the nondegenerate domain. -/
theorem matveevRationalEstimate_of_nondegenerate (h:MatveevNondegenerateEstimate) :
    MatveevRationalEstimate := by
  intro ι _ a b c A B ha hb hA hB hc
  dsimp only
  intro hne
  let term:ι→ℝ:=fun i=>(c i:ℝ)*(Real.log (a i)-Real.log (b i))
  change (∑i,term i)≠0 at hne
  change -((2:ℝ)^(6*Fintype.card ι+20)*(∏i,A i)*(1+Real.log B))<
    Real.log |∑i,term i|
  by_cases hcancel : |∑i,term i|=∑i,|term i|
  · exact matveev_of_no_cancellation a b c A B ha hb hA hB hcancel hne
  have hcancel' : |∑i,term i|<∑i,|term i| :=
    lt_of_le_of_ne (Finset.abs_sum_le_sum_abs _ _) hcancel
  let S:Finset ι:=univ.filter (fun i=>term i≠0)
  have hmem (i:ι) : i∈S↔term i≠0 := by simp [S]
  obtain ⟨i₀,-,hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hiS : i₀∈S := (hmem i₀).mpr hi₀
  by_cases hcard : 2≤S.card
  · have hsum : (∑i:S,term i)=∑i:ι,term i := by
      rw [Finset.sum_coe_sort S term]
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      exact not_ne_iff.mp (mt (hmem i).mpr hi)
    have habssum : (∑i:S,|term i|)=∑i:ι,|term i| := by
      rw [Finset.sum_coe_sort S (fun i=>|term i|)]
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      rw [not_ne_iff.mp (mt (hmem i).mpr hi),abs_zero]
    have hc0 (i:S) : c i≠0 := by
      intro heq
      have hz := (hmem i).mp i.property
      simp [term,heq] at hz
    have hab (i:S) : a i≠b i := by
      intro heq
      have hz := (hmem i).mp i.property
      simp [term,heq] at hz
    have hh := h S (by simpa only [Fintype.card_coe] using hcard)
      (fun i=>a i) (fun i=>b i) (fun i=>c i) (fun i=>A i) B
      (fun i=>ha i) (fun i=>hb i) hc0 hab (fun i=>hA i) hB (fun i=>hc i)
    change (∑i:S,term i)≠0→|∑i:S,term i|<∑i:S,|term i|→_ at hh
    rw [hsum,habssum] at hh
    have hbound := hh hne hcancel'
    have hmono := matveev_height_product_mono (Finset.subset_univ S) A
      (fun i _=>(hA i).2.2)
    rw [←Finset.prod_coe_sort S A] at hmono
    simp only [Finset.card_univ] at hmono
    have hbudget := mul_le_mul_of_nonneg_right hmono
      (show 0≤1+Real.log B by linarith [Real.log_nonneg hB])
    exact (neg_le_neg hbudget).trans_lt (by simpa only [Fintype.card_coe] using hbound)
  · have hcard' : S.card≤1 := by omega
    have hsupp (i:ι) (hi:i≠i₀) : term i=0 := by
      by_contra hh
      have his := (hmem i).mpr hh
      exact hi (Finset.card_le_one.mp hcard' i his i₀ hiS)
    exact matveev_of_single_support a b c A B ha hb hA hB i₀ hsupp hne

theorem matveevRationalEstimate_iff_nondegenerate :
    MatveevRationalEstimate↔MatveevNondegenerateEstimate :=
  ⟨MatveevRationalEstimate.nondegenerate,matveevRationalEstimate_of_nondegenerate⟩

/-- Cancelling a common positive divisor does not change a rational
logarithm. This also covers unreduced representatives of a unit. -/
theorem log_nat_div_gcd_sub {a b:ℕ} (ha:0<a) (hb:0<b) :
    Real.log (a/Nat.gcd a b:ℕ)-Real.log (b/Nat.gcd a b:ℕ)=
      Real.log a-Real.log b := by
  have hg : 0<Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have ha' : 0<a/Nat.gcd a b := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hb' : 0<b/Nat.gcd a b := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hgR : (0:ℝ)<Nat.gcd a b := by exact_mod_cast hg
  have haR : (0:ℝ)<(a/Nat.gcd a b:ℕ) := by exact_mod_cast ha'
  have hbR : (0:ℝ)<(b/Nat.gcd a b:ℕ) := by exact_mod_cast hb'
  have haeq : (a:ℝ)=(a/Nat.gcd a b:ℕ)*(Nat.gcd a b:ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  have hbeq : (b:ℝ)=(b/Nat.gcd a b:ℕ)*(Nat.gcd a b:ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  conv_rhs => rw [haeq,hbeq,Real.log_mul haR.ne' hgR.ne',Real.log_mul hbR.ne' hgR.ne']
  ring

/-- The remaining transcendence input may further be restricted to
reduced rational representatives, without changing any constant. -/
def MatveevCoprimeNondegenerateEstimate : Prop :=
  ∀(ι:Type) [Fintype ι],2≤Fintype.card ι→
    ∀(a b:ι→ℕ) (c:ι→ℤ) (A:ι→ℝ) (B:ℝ),
    (∀i,0<a i)→(∀i,0<b i)→(∀i,Nat.Coprime (a i) (b i))→
    (∀i,c i≠0)→(∀i,a i≠b i)→
    (∀i,Real.log (a i)≤A i ∧ Real.log (b i)≤A i ∧ (4/25:ℝ)≤A i)→
    1≤B→(∀i,|(c i:ℝ)|≤B)→
    let Λ:=∑i,(c i:ℝ)*(Real.log (a i)-Real.log (b i))
    Λ≠0→|Λ|<∑i,|(c i:ℝ)*(Real.log (a i)-Real.log (b i))|→
    -((2:ℝ)^(6*Fintype.card ι+20)*(∏i,A i)*(1+Real.log B))<Real.log |Λ|

theorem MatveevNondegenerateEstimate.coprime (h:MatveevNondegenerateEstimate) :
    MatveevCoprimeNondegenerateEstimate := by
  intro ι _ hcard a b c A B ha hb _ hc0 hab hA hB hc
  exact h ι hcard a b c A B ha hb hc0 hab hA hB hc

/-- Gcd normalization preserves the logarithmic form and decreases
each allowed numerator and denominator height. -/
theorem matveevNondegenerateEstimate_of_coprime
    (h:MatveevCoprimeNondegenerateEstimate) : MatveevNondegenerateEstimate := by
  intro ι _ hcard a b c A B ha hb hc0 hab hA hB hc
  let a':ι→ℕ:=fun i=>a i/Nat.gcd (a i) (b i)
  let b':ι→ℕ:=fun i=>b i/Nat.gcd (a i) (b i)
  have hg (i:ι) : 0<Nat.gcd (a i) (b i) := Nat.gcd_pos_of_pos_left _ (ha i)
  have ha' (i:ι) : 0<a' i := Nat.div_pos (Nat.gcd_le_left _ (ha i)) (hg i)
  have hb' (i:ι) : 0<b' i := Nat.div_pos (Nat.gcd_le_right _ (hb i)) (hg i)
  have hcoprime (i:ι) : Nat.Coprime (a' i) (b' i) :=
    Nat.coprime_div_gcd_div_gcd (hg i)
  have hlog (i:ι) : Real.log (a' i)-Real.log (b' i)=
      Real.log (a i)-Real.log (b i) := log_nat_div_gcd_sub (ha i) (hb i)
  have hab' (i:ι) : a' i≠b' i := by
    intro heq
    apply hab i
    calc
      a i = a' i*Nat.gcd (a i) (b i) := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ = b' i*Nat.gcd (a i) (b i) := by rw [heq]
      _ = b i := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hA' (i:ι) : Real.log (a' i)≤A i ∧ Real.log (b' i)≤A i ∧ (4/25:ℝ)≤A i := by
    refine ⟨?_,?_,(hA i).2.2⟩
    · exact (Real.log_le_log (by exact_mod_cast ha' i)
        (by exact_mod_cast Nat.div_le_self (a i) (Nat.gcd (a i) (b i)))).trans (hA i).1
    · exact (Real.log_le_log (by exact_mod_cast hb' i)
        (by exact_mod_cast Nat.div_le_self (b i) (Nat.gcd (a i) (b i)))).trans (hA i).2.1
  have hh := h ι hcard a' b' c A B ha' hb' hcoprime hc0 hab' hA' hB hc
  dsimp only at hh ⊢
  simpa only [hlog] using hh

/-- Exact equivalence between the original rational input and its
nonzero, nonunit, reduced, genuinely cancelling domain. -/
theorem matveevRationalEstimate_iff_coprime_nondegenerate :
    MatveevRationalEstimate↔MatveevCoprimeNondegenerateEstimate :=
  ⟨fun h=>h.nondegenerate.coprime,
    fun h=>matveevRationalEstimate_of_nondegenerate
      (matveevNondegenerateEstimate_of_coprime h)⟩

end Laguerre
