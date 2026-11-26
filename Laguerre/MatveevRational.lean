import Laguerre.LogarithmicForms

/-!
# The rational-base logarithmic-form input

This file states the degree-one specialization of the logarithmic-form
estimate used in the paper, with a uniform explicit constant. It is a
proposition supplied as a hypothesis, not an axiom or a claimed Lean proof
of Matveev's theorem. Numerators and denominators need not be coprime;
their separate logarithms majorize the rational logarithmic height.

The prime-base interface used earlier in the development follows from
this single rational-base statement by a proved specialization.

Reference: E. M. Matveev, "An explicit lower bound for a homogeneous
rational linear form in logarithms of algebraic numbers. II",
Izvestiya: Mathematics 64 (2000), Corollary 2.3, p. 1219.
https://www.mathnet.ru/links/5646f8921f46364ead641a660a874d86/im314_eng.pdf
For `D = κ = 1`, the second permitted constant is `2^(6t+20)`.
Ordering the heights with the largest last bounds Matveev's weighted
parameter `B_M` by `B* = max(1, max_i |c_i|)`; the coefficient hypothesis
then gives `B* ≤ B`. Removing
zero logarithms or coefficients and reinserting them only enlarges the
bound, since each additional slot multiplies its size by at least
`64*(4/25) > 1`.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- The rational-base form of Matveev's bound with the corollary's
constant `2^(6t+20)`. Zero coefficients and unit bases are allowed;
`Aᵢ ≥ 0.16` makes inserting those terms harmless. -/
def MatveevRationalEstimate : Prop :=
  ∀ (ι : Type) [Fintype ι] (a b : ι → ℕ) (c : ι → ℤ)
    (A : ι → ℝ) (B : ℝ),
    (∀ i, 0<a i) → (∀ i, 0<b i) →
    (∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i ∧ (4/25:ℝ) ≤ A i) →
    1≤B → (∀ i, |(c i:ℝ)|≤B) →
    let Λ := ∑ i, (c i:ℝ)*(Real.log (a i)-Real.log (b i))
    Λ≠0 →
      -((2:ℝ)^(6*Fintype.card ι+20)*(∏ i, A i)*(1+Real.log B)) < Real.log |Λ|

/-- The existing prime-base hypothesis is a specialization of the
rational-base theorem; no further transcendence assumption is needed. -/
theorem MatveevRationalEstimate.prime (h : MatveevRationalEstimate) :
    MatveevPrimeEstimate := by
  intro P c B hP hB hc
  let ι := {p : ℕ // p∈P}
  have hlog (p : ι) : (4/25:ℝ) ≤ Real.log p.val := by
    have h2 : (2:ℝ) ≤ p.val := by exact_mod_cast (hP p.val p.property).two_le
    have hhalf := Real.lt_log_one_add_of_pos (x:=(1:ℝ)) (by norm_num)
    norm_num at hhalf
    have hm := Real.log_le_log (by norm_num : (0:ℝ)<2) h2
    linarith
  have hm := h ι (fun p => p.val) (fun _ => 1) (fun p => c p.val)
    (fun p => Real.log p.val) B
    (fun p => (hP p.val p.property).pos) (fun _ => by decide)
    (fun p => ⟨le_rfl,by simpa only [Nat.cast_one,Real.log_one] using
      (show 0≤Real.log p.val by linarith [hlog p]),hlog p⟩)
    hB (fun p => hc p.val p.property)
  simp only [Nat.cast_one,Real.log_one,sub_zero] at hm
  have hsum : (∑ p : ι, (c p.val:ℝ)*Real.log p.val) =
      ∑ p ∈ P, (c p:ℝ)*Real.log p :=
    Finset.sum_coe_sort P (fun p => (c p:ℝ)*Real.log p)
  have hprod : (∏ p : ι, Real.log p.val) = ∏ p ∈ P, Real.log p :=
    Finset.prod_coe_sort P (fun p => Real.log p)
  rw [hsum,hprod] at hm
  change (∑ p ∈ P, (c p:ℝ)*Real.log p) ≠ 0 → _ at hm ⊢
  have hc' : Fintype.card ι=P.card := Fintype.card_coe P
  rw [hc'] at hm
  have hconstant : (2:ℝ)^(6*P.card+20)*(∏ p∈P,Real.log p) =
      (2:ℝ)^20*∏ p∈P,64*Real.log p := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, pow_add, pow_mul]
    norm_num
    ring
  rw [hconstant] at hm
  exact hm

/-- A common absolute constant for forms with at most eight rational
bases. The bases and coefficients remain entirely explicit. -/
theorem MatveevRationalEstimate.eight (h : MatveevRationalEstimate)
    {ι : Type} [Fintype ι] (a b : ι → ℕ) (c : ι → ℤ)
    (A : ι → ℝ) (B : ℝ) (ht : Fintype.card ι ≤ 8)
    (ha : ∀ i, 0<a i) (hb : ∀ i, 0<b i)
    (hA : ∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i ∧ 1≤A i)
    (hB : 1≤B) (hc : ∀ i, |(c i:ℝ)|≤B)
    (hne : (∑ i, (c i:ℝ)*(Real.log (a i)-Real.log (b i))) ≠ 0) :
    -((2:ℝ)^68*(∏ i, A i)*(1+Real.log B)) <
      Real.log |∑ i, (c i:ℝ)*(Real.log (a i)-Real.log (b i))| := by
  have hm := h ι a b c A B ha hb
    (fun i => ⟨(hA i).1,(hA i).2.1,by linarith [(hA i).2.2]⟩) hB hc hne
  have hp : (2:ℝ)^(6*Fintype.card ι+20) ≤ (2:ℝ)^68 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hprod : 0≤∏ i, A i := prod_nonneg (fun i _ => (by linarith [(hA i).2.2]))
  have hlog : 0≤1+Real.log B := by linarith [Real.log_nonneg hB]
  have hbound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp hprod) hlog
  exact (neg_le_neg hbound).trans_lt hm

end Laguerre
