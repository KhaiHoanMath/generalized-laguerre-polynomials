import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.Order.Floor.Div

/-!
# The power-sum step in Laurent interpolation

At infinity, vanishing of traces in all nontrivial character classes constrains
the polynomial whose roots are the conjugate values of a function. The results
below give the Newton identity argument for an arbitrary characteristic-zero
field and a general character order. Vanishing traces in a finite extension give a
cyclic intermediate extension of precisely the asserted degree. Formal power-series
rescaling gives the local vanishing order at infinity and the numerical cutoffs.
-/

namespace Laguerre.Laurent

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [CharZero F] {n e : ℕ}

/-- Vanishing power sums force vanishing elementary symmetric functions at
indices outside the chosen congruence class. -/
theorem esymm_eq_zero_of_power_sums (x : Fin n → F) (heN : e ∣ n)
    (hp : ∀ m, 0 < m → m < n → ¬ e ∣ m → ∑ i, x i ^ m = 0) {k : ℕ}
    (hkn : k ≤ n) (hek : ¬ e ∣ k) :
    (univ.val.map x).esymm k = 0 := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hk0 : k ≠ 0 := by rintro rfl; exact hek (dvd_zero _)
    have hklt : k < n := lt_of_le_of_ne hkn (fun heq => hek (heq ▸ heN))
    have hnew := congrArg (MvPolynomial.aeval (R := F) x)
      (MvPolynomial.mul_esymm_eq_sum (Fin n) F k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
      MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at hnew
    suffices h : (k:F)*(univ.val.map x).esymm k = 0 from
      (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hk0)
    rw [hnew, Finset.sum_eq_zero, mul_zero]
    rintro ⟨a,b⟩ hab
    obtain ⟨hab, ha⟩ := Finset.mem_filter.mp hab
    have hab' : a + b = k := Finset.mem_antidiagonal.mp hab
    by_cases hea : e ∣ a
    · have heb : ¬ e ∣ b := fun hb => hek (hab' ▸ dvd_add hea hb)
      rw [hp b (by omega) (by omega) heb, mul_zero]
    · rw [ih a ha (by omega) hea, mul_zero, zero_mul]

/-- The characteristic polynomial of the list of conjugate values, written
with multiplicities. -/
noncomputable def conjugatePolynomial (x : Fin n → F) : Polynomial F :=
  ((univ.val.map x).map (fun y => X - C y)).prod

/-- The characteristic polynomial is a polynomial in `X^e`. This is the
norm-polynomial conclusion of the Laurent obstruction theorem. -/
theorem conjugatePolynomial_eq_expand (x : Fin n → F) (he : 0 < e) (heN : e ∣ n)
    (hp : ∀ m, 0 < m → m < n → ¬ e ∣ m → ∑ i, x i ^ m = 0) :
    Polynomial.expand F e (Polynomial.contract e (conjugatePolynomial x)) =
      conjugatePolynomial x := by
  classical
  ext k
  rw [Polynomial.coeff_expand he, Polynomial.coeff_contract he.ne']
  by_cases hk : e ∣ k
  · rw [if_pos hk, Nat.div_mul_cancel hk]
  · rw [if_neg hk]
    symm
    by_cases hkn : k ≤ n
    · have hcard : (univ.val.map x).card = n := by simp
      rw [conjugatePolynomial, Multiset.prod_X_sub_C_coeff _ (show k ≤ (univ.val.map x).card by rwa [hcard]), hcard,
        esymm_eq_zero_of_power_sums x heN hp (by omega), mul_zero]
      intro h
      exact hk ((Nat.dvd_sub_iff_right hkn heN).mp h)
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [conjugatePolynomial, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
      simpa only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] using
        (lt_of_not_ge hkn)

/-- Every `e`th root of unity preserves the multiset's underlying root set. -/
theorem roots_stable_under_character (x : Fin n → F) (he : 0 < e) (heN : e ∣ n)
    (hp : ∀ m, 0 < m → m < n → ¬ e ∣ m → ∑ i, x i ^ m = 0)
    {ξ : F} (hξ : ξ ^ e = 1) (i : Fin n) :
    ∃ j, x j = ξ * x i := by
  classical
  let P := conjugatePolynomial x
  have hE : Polynomial.expand F e (Polynomial.contract e P) = P :=
    conjugatePolynomial_eq_expand x he heN hp
  have hforall (a : F) : P.eval (ξ*a) = P.eval a := by
    conv_lhs => rw [← hE, Polynomial.expand_eval, mul_pow, hξ, one_mul]
    rw [← Polynomial.expand_eval, hE]
  have hroot (a : F) : P.eval a = 0 ↔ ∃ j, x j = a := by
    change (((univ.val.map x).map (fun y => X - C y)).prod : Polynomial F).eval a = 0 ↔ _
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    change ∏ j, eval a (X - C (x j)) = 0 ↔ _
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
    exact exists_congr (fun j => eq_comm)
  exact (hroot _).mp ((hforall _).trans ((hroot _).mpr ⟨i,rfl⟩))

end Laguerre.Laurent

namespace Laguerre.Laurent

open Polynomial Finset IntermediateField
open scoped BigOperators IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [CharZero F]
  [FiniteDimensional F L] {e : ℕ}

/-- Vanishing traces force the same minimal polynomial for a nonzero scalar
multiple by a root of unity. -/
theorem minpoly_scaled_eq_of_traces (f : L) (he : 0 < e) (hen : e ∣ Module.finrank F L)
    {ξ : F} (hξ : ξ^e = 1)
    (ht : ∀ m, 0 < m → m < Module.finrank F L → ¬ e ∣ m → Algebra.trace F L (f^m) = 0) :
    minpoly F (algebraMap F L ξ * f) = minpoly F f := by
  classical
  let Ω := AlgebraicClosure F
  let : Field Ω := inferInstanceAs (Field (AlgebraicClosure F))
  let : Algebra F Ω := inferInstanceAs (Algebra F (AlgebraicClosure F))
  let : IsAlgClosed Ω := inferInstanceAs (IsAlgClosed (AlgebraicClosure F))
  let : CharZero Ω := inferInstanceAs (CharZero (AlgebraicClosure F))
  have hcard : Fintype.card (L →ₐ[F] Ω) = Module.finrank F L := by
    rw [Fintype.card_eq_nat_card, ← Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable]
  let E := (Fintype.equivFinOfCardEq hcard).symm
  let x (i : Fin (Module.finrank F L)) : Ω := E i f
  have hp (m : ℕ) (hm₀ : 0 < m) (hm : m < Module.finrank F L) (hem : ¬ e ∣ m) :
      ∑ i, x i ^ m = 0 := by
    have h := trace_eq_sum_embeddings (K := F) (L := L) Ω (x := f^m)
    rw [ht m hm₀ hm hem, map_zero] at h
    calc
      _ = ∑ σ : L →ₐ[F] Ω, σ (f^m) := by
        rw [← E.sum_comp (fun σ : L →ₐ[F] Ω => σ (f^m))]
        simp only [map_pow, x]
      _ = 0 := h.symm
  let i : Fin (Module.finrank F L) := ⟨0, Module.finrank_pos⟩
  have hξ' : (algebraMap F Ω ξ)^e = 1 := by rw [← map_pow, hξ, map_one]
  obtain ⟨j, hj⟩ := roots_stable_under_character x he hen hp hξ' i
  change E j f = algebraMap F Ω ξ * E i f at hj
  have hmul : E i (algebraMap F L ξ * f) = E j f := by
    rw [map_mul, AlgHom.commutes, hj]
  rw [← minpoly.algHom_eq (E i) (E i).injective (algebraMap F L ξ * f), hmul,
    minpoly.algHom_eq (E j) (E j).injective f]

omit [CharZero F] in
/-- A primitive multiplier preserving the minimal polynomial forces all its
nonzero coefficients to have indices divisible by the character order. -/
theorem minpoly_eq_expand_of_scaled {f : L} (hf : f ≠ 0) (he : 0 < e)
    {ξ : F} (hξ : IsPrimitiveRoot ξ e)
    (hscale : minpoly F (algebraMap F L ξ*f) = minpoly F f) :
    expand F e (contract e (minpoly F f)) = minpoly F f := by
  let p := minpoly F f
  have hmon : p.Monic := minpoly.monic (IsIntegral.of_finite F f)
  have hdiv : p ∣ p.scaleRoots ξ := by
    rw [show p = minpoly F (algebraMap F L ξ*f) from hscale.symm]
    apply minpoly.dvd
    rw [hscale]
    exact Polynomial.scaleRoots_aeval_eq_zero (minpoly.aeval F f)
  have heq : p.scaleRoots ξ = p := eq_of_monic_of_dvd_of_natDegree_le hmon
    ((monic_scaleRoots_iff ξ).2 hmon) hdiv (natDegree_scaleRoots _ _).le
  have hpow (k : ℕ) (hk : p.coeff k ≠ 0) : e ∣ p.natDegree - k := by
    have h := congrArg (fun a : Polynomial F => a.coeff k) heq
    rw [coeff_scaleRoots] at h
    exact hξ.dvd_of_pow_eq_one _ (mul_left_cancel₀ hk (h.trans (mul_one _).symm))
  have hd : e ∣ p.natDegree := by
    simpa only [Nat.sub_zero] using hpow 0 (minpoly.coeff_zero_ne_zero (IsIntegral.of_finite F f) hf)
  change expand F e (contract e p) = p
  ext k
  rw [coeff_expand he, coeff_contract he.ne']
  by_cases hek : e ∣ k
  · rw [if_pos hek, Nat.div_mul_cancel hek]
  · rw [if_neg hek]
    symm
    by_contra h
    exact hek ((Nat.dvd_sub_iff_right (le_natDegree_of_ne_zero h) hd).mp (hpow k h))

omit [CharZero F] in
/-- If the minimal polynomial involves only powers of `X^e`, adjoining the
`e`th power of the generator decreases the degree by exactly a factor of `e`. -/
theorem minpoly_natDegree_eq_mul (f : L) (he : 0 < e)
    (hp : expand F e (contract e (minpoly F f)) = minpoly F f) :
    (minpoly F f).natDegree = (minpoly F (f^e)).natDegree * e := by
  let p := minpoly F f
  let q := minpoly F (f^e)
  have hpm : p.Monic := minpoly.monic (IsIntegral.of_finite F _)
  have hqm : q.Monic := minpoly.monic (IsIntegral.of_finite F _)
  have hip : Function.Injective (expand F e) := expand_injective he
  have hqne : expand F e q ≠ 0 := (map_ne_zero_iff (expand F e) hip).2 hqm.ne_zero
  have hcoe : contract e p ≠ 0 := fun h => hpm.ne_zero (hp.symm.trans (by rw [h, map_zero]))
  have h₁ : p ∣ expand F e q := minpoly.dvd F f (by rw [expand_aeval]; exact minpoly.aeval F _)
  have h₂ : q ∣ contract e p := minpoly.dvd F (f^e) (by
    rw [← expand_aeval, hp]; exact minpoly.aeval F f)
  have h := natDegree_le_of_dvd h₁ hqne
  rw [natDegree_expand] at h
  apply le_antisymm h
  have H := Nat.mul_le_mul_right e (natDegree_le_of_dvd h₂ hcoe)
  have hd : (contract e p).natDegree * e = p.natDegree :=
    (natDegree_expand e (contract e p)).symm.trans (congrArg natDegree hp)
  rwa [hd] at H

/-- The algebraic conclusion of the Laurent interpolation theorem. The
intermediate fields are explicitly `F(f)` and `F(f^e)` inside it. -/
theorem cyclic_intermediate_of_traces {f : L} (hf : f ≠ 0) (he : 0 < e)
    (hen : e ∣ Module.finrank F L) {ξ : F} (hξ : IsPrimitiveRoot ξ e)
    (ht : ∀ m, 0 < m → m < Module.finrank F L → ¬ e ∣ m → Algebra.trace F L (f^m) = 0) :
    ∃ (S : IntermediateField F L) (M : IntermediateField F S),
      Module.finrank M S = e ∧ IsGalois M S ∧ IsCyclic (S ≃ₐ[M] S) := by
  let S := F⟮f⟯
  let g : S := AdjoinSimple.gen F f
  let M := F⟮g^e⟯
  let pb := adjoin.powerBasis (IsIntegral.of_finite F f)
  have hpgen : pb.gen = g := adjoin.powerBasis_gen _
  have hgen : F⟮g⟯ = ⊤ := by
    apply (eq_adjoin_of_eq_algebra_adjoin F _ ⊤ ?_).symm
    rw [← hpgen]
    exact pb.adjoin_gen_eq_top.symm
  have hprim : M⟮g⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top F hgen
  have hscale := minpoly_scaled_eq_of_traces f he hen hξ.pow_eq_one ht
  have hexp := minpoly_eq_expand_of_scaled hf he hξ hscale
  have hdeg := minpoly_natDegree_eq_mul f he hexp
  have hM : (minpoly F (f^e)).natDegree = Module.finrank F M := by
    rw [show minpoly F (f^e) = minpoly F (g^e) from minpoly.algHom_eq S.val S.val.injective (g^e)]
    exact (adjoin.finrank (IsIntegral.of_finite F (g^e))).symm
  rw [hM, ← adjoin.finrank (IsIntegral.of_finite F f)] at hdeg
  have hrank : Module.finrank M S = e := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := F) (M := M))
    exact (Module.finrank_mul_finrank F M S).trans hdeg
  have hprimroot : (primitiveRoots (Module.finrank M S) M).Nonempty := by
    rw [hrank]
    exact ⟨algebraMap F M ξ, (mem_primitiveRoots he).2 (hξ.map_of_injective (algebraMap F M).injective)⟩
  refine ⟨S,M,hrank,?_⟩
  apply ((isCyclic_tfae M S hprimroot).out 2 0).mp
  refine ⟨g, ?_, hprim⟩
  rw [hrank]
  exact ⟨⟨g^e, mem_adjoin_simple_self F (g^e)⟩,rfl⟩

/-- If the character order is strictly between one and the cover degree,
the trace obstruction produces a proper nontrivial intermediate field. -/
theorem exists_proper_intermediate_of_traces {f : L} (hf : f ≠ 0) (he : 1 < e)
    (hen : e ∣ Module.finrank F L) (hlt : e < Module.finrank F L)
    {ξ : F} (hξ : IsPrimitiveRoot ξ e)
    (ht : ∀ m, 0 < m → m < Module.finrank F L → ¬ e ∣ m → Algebra.trace F L (f^m) = 0) :
    ∃ T : IntermediateField F L, T ≠ ⊥ ∧ T ≠ ⊤ := by
  obtain ⟨S,M,hrank,_,_⟩ := cyclic_intermediate_of_traces hf (Nat.zero_lt_of_lt he) hen hξ ht
  have htower := Module.finrank_mul_finrank F M S
  rw [hrank] at htower
  have hpos := Module.finrank_pos (R := F) (M := M)
  by_cases hS : S = ⊤
  · have hs : Module.finrank F S = Module.finrank F L := hS ▸ finrank_top'
    rw [hs] at htower
    let T := M.map S.val
    have hT : Module.finrank F M = Module.finrank F T := (M.equivMap S.val).toLinearEquiv.finrank_eq
    refine ⟨T, ?_, ?_⟩
    · intro h
      rw [h, IntermediateField.finrank_bot] at hT
      rw [hT, one_mul] at htower
      exact hlt.ne htower
    · intro h
      rw [h, finrank_top'] at hT
      have hprod := Nat.mul_lt_mul_of_pos_left he hpos
      rw [Nat.mul_one, htower, ← hT] at hprod
      exact hprod.false
  · refine ⟨S, ?_, hS⟩
    intro h
    have hs : Module.finrank F S = 1 := h ▸ IntermediateField.finrank_bot
    rw [hs] at htower
    exact he.not_ge ((Nat.le_mul_of_pos_left e hpos).trans_eq htower)

end Laguerre.Laurent

open scoped BigOperators
namespace Laguerre.Laurent
open Finset

/-- Raising two branches vanishing at the origin to a positive power
improves the order of their congruence by the power minus one. -/
theorem pow_dvd_sub_powers {R : Type*} [CommRing R] {t a b : R} {N : ℕ}
    (ha : t ∣ a) (hb : t ∣ b) (hab : t^N ∣ a-b) (k : ℕ) :
    t^(N+k) ∣ a^(k+1)-b^(k+1) := by
  induction k with
  | zero => simpa only [Nat.add_zero, Nat.zero_add, pow_one] using hab
  | succ k ih =>
    have h₁ : t^(N+(k+1)) ∣ (a-b)*a^(k+1) := by
      rw [pow_add]
      exact mul_dvd_mul hab (pow_dvd_pow_of_dvd ha _)
    have h₂ : t^(N+(k+1)) ∣ (a^(k+1)-b^(k+1))*b := by
      rw [← Nat.add_assoc, pow_succ]
      exact mul_dvd_mul ih hb
    convert dvd_add h₁ h₂ using 1; ring

/-- If the local branches agree with a nontrivial character through order
`N-1`, their `m`th powers cancel to order at least `N+m-1`. -/
theorem local_power_trace_vanishing {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {q e m N : ℕ} (hm : 0 < m) (heq : e ∣ q) (hem : ¬ e ∣ m)
    {ξ : F} (hξ : IsPrimitiveRoot ξ e) {t f : R} (hf : t ∣ f)
    (branch : ℕ → R) (hbranch : ∀ j < q, t ∣ branch j)
    (hjet : ∀ j < q, t^N ∣ branch j - algebraMap F R (ξ^j)*f) :
    t^(N+(m-1)) ∣ ∑ j ∈ range q, branch j ^ m := by
  have hne : ξ^m - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hem (hξ.dvd_of_pow_eq_one _ h))
  have hgeom : ∑ j ∈ range q, (ξ^m)^j = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hne
    rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, (hξ.pow_eq_one_iff_dvd q).2 heq,
      one_pow, sub_self]
  have hsum : ∑ j ∈ range q, (algebraMap F R (ξ^j)*f)^m = 0 := by
    simp_rw [mul_pow, ← map_pow, ← pow_mul, Nat.mul_comm _ m, pow_mul]
    rw [← Finset.sum_mul, ← map_sum, hgeom, map_zero, zero_mul]
  have hdiff : t^(N+(m-1)) ∣ ∑ j ∈ range q, (branch j ^ m - (algebraMap F R (ξ^j)*f)^m) := by
    apply dvd_sum
    intro j hj
    have h := pow_dvd_sub_powers (hbranch j (mem_range.mp hj))
      (dvd_mul_of_dvd_right hf _) (hjet j (mem_range.mp hj)) (m-1)
    rwa [Nat.sub_add_cancel (by omega)] at h
  rwa [sum_sub_distrib, hsum, sub_zero] at hdiff

open PowerSeries

/-- A jet supported in one congruence class transforms by its character
modulo the first discarded power. -/
theorem rescale_jet_congruence {F : Type*} [Field F] (f : PowerSeries F)
    {q N a : ℕ} {ζ : F} (hζ : ζ^q = 1)
    (hsupp : ∀ r < N, coeff r f ≠ 0 → r ≡ a [MOD q]) (j : ℕ) :
    X^N ∣ rescale (ζ^j) f - C ((ζ^a)^j)*f := by
  refine X_pow_dvd_iff.mpr fun r hr => ?_
  rw [map_sub, coeff_rescale, coeff_C_mul]
  by_cases hf : coeff r f = 0
  · simp [hf]
  · have h := pow_eq_pow_of_modEq (hsupp r hr hf) hζ
    rw [← pow_mul, Nat.mul_comm j r, pow_mul, h, sub_self]

/-- A local trace as a series in the uniformizer downstairs. -/
noncomputable def descentSeries {F : Type*} [Field F] (q : ℕ) (f : PowerSeries F) :
    PowerSeries F := mk fun k => (q : F) * coeff (q*k) f

/-- Substitution of the ramified parameter into the descended series recovers
the sum over the ramification orbit. -/
theorem expand_descentSeries {F : Type*} [Field F] {q : ℕ} (hq : 0 < q) {ζ : F}
    (hζ : IsPrimitiveRoot ζ q) (f : PowerSeries F) :
    expand q hq.ne' (descentSeries q f) = ∑ j ∈ range q, rescale (ζ^j) f := by
  ext k
  rw [map_sum]
  simp_rw [coeff_rescale, ← pow_mul, Nat.mul_comm _ k, pow_mul]
  by_cases hk : q ∣ k
  · obtain ⟨l,rfl⟩ := hk
    rw [coeff_expand_mul, descentSeries, coeff_mk]
    simp [pow_mul, hζ.pow_eq_one]
  · rw [coeff_expand_of_not_dvd _ _ _ hk, ← sum_mul]
    have hn : ζ^k - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hk (hζ.dvd_of_pow_eq_one _ h))
    have hsum : ∑ j ∈ range q, (ζ^k)^j = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hn
      rw [geom_sum_mul, ← pow_mul, Nat.mul_comm k q, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    rw [hsum, zero_mul]

/-- A character jet on each branch forces the descended local power trace
to vanish to order at least `⌈(N+m-1)/q⌉`. -/
theorem local_trace_order {F : Type*} [Field F] (f : PowerSeries F)
    {ζ : F} {q N a e m : ℕ} (hq : 0 < q) (hm : 0 < m) (heq : e ∣ q) (hem : ¬ e ∣ m)
    (hζ : IsPrimitiveRoot ζ q) (hchar : IsPrimitiveRoot (ζ^a) e)
    (h0 : constantCoeff f = 0) (hsupp : ∀ r < N, coeff r f ≠ 0 → r ≡ a [MOD q]) :
    X^((N+(m-1)) ⌈/⌉ q) ∣ descentSeries q (f^m) := by
  have h := local_power_trace_vanishing hm heq hem hchar (X_dvd_iff.mpr h0)
    (fun j => rescale (ζ^j) f) (fun j _ => X_dvd_iff.mpr (by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, h0]))
    (fun j _ => rescale_jet_congruence f hζ.pow_eq_one hsupp j)
  simp_rw [← map_pow] at h
  rw [← expand_descentSeries hq hζ] at h
  apply X_pow_dvd_iff.mpr
  intro l hl
  have hmul : q*l < N+(m-1) := lt_of_not_ge (fun hmul =>
    hl.not_ge ((ceilDiv_le_iff_le_mul hq).mpr hmul))
  simpa only [coeff_expand_mul] using X_pow_dvd_iff.mp h (q*l) hmul

/-- The contribution of the finite branch values to the pole degree.
At each value `ram i` is the largest ramification index in its fiber. -/
def finitePoleBudget {ι : Type*} [Fintype ι] (ram : ι → ℕ) (m : ℕ) : ℕ :=
  ∑ i, m*(ram i-1)/ram i

theorem finitePoleBudget_le {ι : Type*} [Fintype ι] (ram : ι → ℕ)
    (hr : ∀ i, 0 < ram i) {m : ℕ} (hm : 0 < m) :
    finitePoleBudget ram m ≤ Fintype.card ι * (m-1) := by
  unfold finitePoleBudget
  calc
    _ ≤ ∑ _i : ι, (m-1) := by
      apply Finset.sum_le_sum
      intro i _
      have h := (Nat.div_lt_iff_lt_mul (hr i)).mpr
        (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (hr i) (by decide : 0 < 1)) hm)
      omega
    _ = _ := by simp

/-- The uniform choice `D=q*B*(n-2)` exceeds every nontrivial-character
pole budget in the Laurent cutoff. -/
theorem uniform_cutoff {ι : Type*} [Fintype ι] (ram : ι → ℕ) (hr : ∀ i, 0 < ram i)
    {n q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmn : m < n) :
    finitePoleBudget ram m < (q*(Fintype.card ι*(n-2)) + q + m) ⌈/⌉ q := by
  have h := (finitePoleBudget_le ram hr hm).trans
    (Nat.mul_le_mul_left _ (show m-1 ≤ n-2 by omega))
  by_contra! hbad
  have hbad' := (ceilDiv_le_iff_le_mul hq).mp hbad
  have hle := Nat.mul_le_mul_left q h
  omega

/-- In the Laguerre specialization there are `n-1` finite branch values.
The cutoff `D=2n²` meets the Laurent inequality for every required power. -/
theorem laguerre_cutoff {n m : ℕ} (hn : 4 ≤ n) (hm : 0 < m) (hmn : m < n) :
    finitePoleBudget (fun i : Fin (n-1) => i.val+2) m <
      (2*n^2 + 2 + m) ⌈/⌉ 2 := by
  have h := finitePoleBudget_le (fun i : Fin (n-1) => i.val+2) (by intro; omega) hm
  simp only [Fintype.card_fin] at h
  have h' : (n-1)*(m-1) ≤ n^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hle := Nat.mul_le_mul_left 2 (h.trans h')
  by_contra! hbad
  have hbad' := (ceilDiv_le_iff_le_mul (by decide : 0 < 2)).mp hbad
  omega

end Laguerre.Laurent
