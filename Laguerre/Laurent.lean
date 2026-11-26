import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The power-sum step in Laurent interpolation

At infinity, vanishing of traces in all nontrivial character classes constrains
the polynomial whose roots are the conjugate values of a function. The results
below give the Newton identity argument for an arbitrary characteristic-zero
field and a general character order.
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
