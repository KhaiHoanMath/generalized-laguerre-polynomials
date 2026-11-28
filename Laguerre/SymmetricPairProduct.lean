import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

/-!
# The universal ordered-pair numerator

For two functions `u,d` on a finite root set, take the product of
`u(i)*d(j)+u(j)*d(i)` over ordered distinct pairs. This expression is
symmetric. The fundamental theorem of symmetric polynomials therefore
expresses it in the coefficients of a monic polynomial. The resulting
identity is valid under every coefficient specialization, including
specializations where some roots coincide.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset
open scoped Classical

/-- Ordered-pair numerator, with diagonal factors set equal to one. -/
def symmetricPairProduct {ι R : Type*} [Fintype ι] [CommRing R]
    (u d : ι → R) : R :=
  ∏ i, ∏ j, if i = j then 1 else u i*d j + u j*d i

theorem map_symmetricPairProduct {ι R S : Type*} [Fintype ι]
    [CommRing R] [CommRing S] (φ : R →+* S) (u d : ι → R) :
    φ (symmetricPairProduct u d) =
      symmetricPairProduct (φ ∘ u) (φ ∘ d) := by
  simp only [symmetricPairProduct, map_prod]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h]

theorem symmetricPairProduct_reindex {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] (e : ι ≃ κ) (u d : κ → R) :
    symmetricPairProduct (u ∘ e) (d ∘ e) = symmetricPairProduct u d := by
  unfold symmetricPairProduct
  apply Fintype.prod_equiv e
  intro i
  apply Fintype.prod_equiv e
  intro j
  simp only [Function.comp_def, Equiv.apply_eq_iff_eq]

/-- The diagonal convention is exactly the product over all distinct
ordered pairs. -/
theorem symmetricPairProduct_eq_prod_erase {ι R : Type*} [Fintype ι]
    [CommRing R] (u d : ι → R) :
    symmetricPairProduct u d =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (u i*d j + u j*d i) := by
  unfold symmetricPairProduct
  apply prod_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => if i = j then 1 else u i*d j + u j*d i) (mem_univ i)]
  simp only [ite_true, one_mul]
  apply prod_congr rfl
  intro j hj
  rw [if_neg (Ne.symm (mem_erase.mp hj).1)]

/-- Simultaneous scaling of the two families contributes one factor
for each of the `card ι * (card ι-1)` ordered distinct pairs. -/
theorem symmetricPairProduct_mul {ι R : Type*} [Fintype ι]
    [CommRing R] (u d : ι → R) (c e : R) :
    symmetricPairProduct (fun i => c*u i) (fun i => e*d i) =
      (c*e)^(Fintype.card ι*(Fintype.card ι-1))*symmetricPairProduct u d := by
  rw [symmetricPairProduct_eq_prod_erase, symmetricPairProduct_eq_prod_erase]
  have hi (i : ι) :
      (∏ j ∈ univ.erase i, (c*u i*(e*d j)+c*u j*(e*d i))) =
        (c*e)^(Fintype.card ι-1)*(∏ j ∈ univ.erase i, (u i*d j+u j*d i)) := by
    calc
      _ = ∏ j ∈ univ.erase i, (c*e)*(u i*d j+u j*d i) := by
        apply prod_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ]
  simp_rw [hi]
  rw [prod_mul_distrib, prod_const, card_univ, ← pow_mul, Nat.mul_comm]

/-- One divisible off-diagonal factor in each row gives a divisible
power in the complete ordered-pair product. -/
theorem pow_card_dvd_symmetricPairProduct {ι R : Type*} [Fintype ι]
    [CommRing R] (u d : ι → R) (e : ι → ι) (he : ∀ i, e i ≠ i)
    (q : R) (hq : ∀ i, q ∣ u i*d (e i)+u (e i)*d i) :
    q^Fintype.card ι ∣ symmetricPairProduct u d := by
  rw [symmetricPairProduct_eq_prod_erase]
  have h := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun _ : ι => q)
    (fun i => ∏ j ∈ Finset.univ.erase i, (u i*d j+u j*d i)) (by
      intro i _
      exact (hq i).trans (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨he i,mem_univ _⟩)))
  simpa only [Finset.prod_const, Finset.card_univ] using h

private def pairRootExpression {A : Type*} [CommRing A] (n : ℕ) (W D : A[X]) :
    MvPolynomial (Fin n) A :=
  symmetricPairProduct
    (fun i => W.eval₂ MvPolynomial.C (MvPolynomial.X i))
    (fun i => D.eval₂ MvPolynomial.C (MvPolynomial.X i))

private theorem map_eval₂_root {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {n : ℕ} (r : Fin n → B) (W : A[X]) (i : Fin n) :
    MvPolynomial.eval₂Hom φ r (W.eval₂ MvPolynomial.C (MvPolynomial.X i)) =
      W.eval₂ φ (r i) := by
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval₂Hom φ r).comp MvPolynomial.C = φ := by
    ext a
    simp
  rw [hc]
  simp

private theorem pairRootExpression_symmetric {A : Type*} [CommRing A]
    (n : ℕ) (W D : A[X]) : (pairRootExpression n W D).IsSymmetric := by
  intro e
  let φ : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) A :=
    (MvPolynomial.rename e).toRingHom
  change φ (symmetricPairProduct _ _) = symmetricPairProduct _ _
  rw [map_symmetricPairProduct]
  have he (P : A[X]) :
      φ ∘ (fun i => P.eval₂ MvPolynomial.C (MvPolynomial.X i)) =
        (fun i => P.eval₂ MvPolynomial.C (MvPolynomial.X i)) ∘ e := by
    funext i
    simp only [Function.comp_def]
    rw [Polynomial.hom_eval₂]
    have hc : φ.comp MvPolynomial.C = MvPolynomial.C := by
      ext a
      simp [φ]
    rw [hc]
    simp [φ]
  rw [he W, he D, symmetricPairProduct_reindex]

private def pairElementaryForm {A : Type*} [CommRing A]
    (n : ℕ) (W D : A[X]) : MvPolynomial (Fin n) A :=
  (MvPolynomial.esymmAlgEquiv (Fin n) A (Fintype.card_fin n)).symm
    ⟨pairRootExpression n W D, pairRootExpression_symmetric n W D⟩

private theorem pairElementaryForm_identity {A : Type*} [CommRing A]
    (n : ℕ) (W D : A[X]) :
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) A (i+1))
      (pairElementaryForm n W D) = pairRootExpression n W D := by
  rw [← MvPolynomial.esymmAlgHom_apply]
  exact congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv
    (Fin n) A (Fintype.card_fin n)).apply_symm_apply
      ⟨pairRootExpression n W D, pairRootExpression_symmetric n W D⟩)

/-- The pair product expressed in the signed coefficients of `P`.
When `P` is monic of degree `n`, this is the product over its roots. -/
def integralPairProduct {A : Type*} [CommRing A]
    (n : ℕ) (P W D : A[X]) : A :=
  MvPolynomial.eval (fun i : Fin n => (-1)^(i.val+1)*P.coeff (n-(i.val+1)))
    (pairElementaryForm n W D)

/-- The universal coefficient identity, specialized to any indexed
factorization. No separability or field hypothesis is required. -/
theorem integralPairProduct_specialize {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ) (P W D : A[X]) (r : Fin n → B)
    (hP : P.map φ = ∏ i, (X - C (r i))) :
    φ (integralPairProduct n P W D) =
      symmetricPairProduct (fun i => W.eval₂ φ (r i))
        (fun i => D.eval₂ φ (r i)) := by
  let ev : MvPolynomial (Fin n) A →+* B := MvPolynomial.eval₂Hom φ r
  let elem : MvPolynomial (Fin n) A →ₐ[A] MvPolynomial (Fin n) A :=
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) A (i+1))
  let roots : Multiset B := Finset.univ.val.map r
  have hcard : roots.card = n := by simp [roots]
  have hP' : P.map φ = (roots.map fun a => X-C a).prod := by
    simpa [roots, Multiset.map_map, Function.comp_def, Fin.prod_ofFn]
      using hP
  have hsign (i : Fin n) :
      φ ((-1)^(i.val+1)*P.coeff (n-(i.val+1))) = roots.esymm (i.val+1) := by
    have hi : i.val+1 ≤ n := i.isLt
    rw [map_mul, map_pow, map_neg, map_one, ← coeff_map, hP',
      Multiset.prod_X_sub_C_coeff roots (show n-(i.val+1) ≤ roots.card by omega),
      hcard, Nat.sub_sub_self hi, ← mul_assoc, ← mul_pow]
    simp
  have hes (i : Fin n) :
      ev (MvPolynomial.esymm (Fin n) A (i+1)) = roots.esymm (i.val+1) := by
    simp only [ev, MvPolynomial.esymm, map_sum, map_prod,
      MvPolynomial.eval₂Hom_X', roots, Finset.esymm_map_val]
  have hcomp : ev.comp elem.toRingHom =
      φ.comp (MvPolynomial.eval (fun i : Fin n =>
        (-1)^(i.val+1)*P.coeff (n-(i.val+1)))) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [ev, elem, MvPolynomial.algebraMap_eq]
    · intro i
      simp [elem, hsign, hes]
  change (φ.comp (MvPolynomial.eval _)) (pairElementaryForm n W D) = _
  rw [← hcomp, RingHom.comp_apply]
  change ev (MvPolynomial.aeval _ (pairElementaryForm n W D)) = _
  rw [pairElementaryForm_identity]
  change ev (symmetricPairProduct _ _) = _
  rw [map_symmetricPairProduct]
  congr 1 <;> funext i <;> exact map_eval₂_root φ r _ i

/-- A monic polynomial with a complete injective list of roots is the
product of the corresponding linear factors, over any integral domain. -/
theorem monic_eq_prod_X_sub_C_of_injective {A : Type*} [CommRing A] [IsDomain A]
    {n : ℕ} (P : A[X]) (hm : P.Monic) (hdeg : P.natDegree=n)
    (r : Fin n → A) (hr : Function.Injective r) (hroot : ∀ i, P.eval (r i)=0) :
    P=∏ i, (X-C (r i)) := by
  let S : Finset A := Finset.univ.image r
  have hcard : S.card=n := by simp [S,Finset.card_image_of_injective _ hr]
  have hroots : P.roots=S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
      (by intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact hroot i)
      (by rw [hdeg,hcard]) hm.ne_zero
  have hc : P.roots.card=P.natDegree := by rw [hroots,hdeg]; exact hcard
  rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc,
    hroots, ← Finset.prod_eq_multiset_prod]
  dsimp only [S]
  rw [Finset.prod_image]
  exact fun i _ j _ hij => hr hij

end Laguerre
