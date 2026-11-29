import Laguerre.SlabAuxiliaryFunctions
import BakerWustholz.BWPublic007

/-!
# Centered invariant derivatives of slab polynomials

Multiplication by the monomial translating a signed slab conjugates each
Euler derivation by a scalar. This module proves the conjugated monomial
formulas and connects the arithmetic mixed moments to actual invariant
polynomial derivatives.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

/-- Euler differentiation conjugated by the monomial translating the slab. -/
def centeredEulerEnd {r : ℕ} (c : Fin r → ℂ) (M : Fin r → ℕ) :
    Module.End ℂ (MvPolynomial (Fin (r+1)) ℂ) :=
  Work.BW.TC.eulerEnd c-(∑ i, c i*(M i:ℂ)) • 1

theorem eulerEnd_monomial {r : ℕ} (c : Fin r → ℂ)
    (d : Fin (r+1) →₀ ℕ) (a : ℂ) :
    Work.BW.TC.eulerEnd c (MvPolynomial.monomial d a)=
      MvPolynomial.monomial d ((∑ i, c i*(d i.succ:ℂ))*a) := by
  rw [Work.BW.TC.eulerEnd_apply]
  have hp (i : Fin r) :
      MvPolynomial.C (c i)*MvPolynomial.X i.succ*
          MvPolynomial.pderiv i.succ (MvPolynomial.monomial d a)=
        MvPolynomial.monomial d (c i*(d i.succ:ℂ)*a) := by
    rw [mul_assoc,MvPolynomial.X_mul_pderiv_monomial,
      MvPolynomial.smul_monomial,MvPolynomial.C_mul_monomial]
    simp only [nsmul_eq_mul]
    congr 1
    ring
  simp_rw [hp]
  rw [←map_sum,←sum_mul]

theorem centeredEulerEnd_monomial {r : ℕ} (c : Fin r → ℂ) (M : Fin r → ℕ)
    (d : Fin (r+1) →₀ ℕ) (a : ℂ) :
    centeredEulerEnd c M (MvPolynomial.monomial d a)=
      MvPolynomial.monomial d ((∑ i, c i*((d i.succ:ℂ)-(M i:ℂ)))*a) := by
  simp only [centeredEulerEnd,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,eulerEnd_monomial,MvPolynomial.smul_monomial,smul_eq_mul]
  rw [←map_sub]
  congr 1
  simp only [mul_sub,sum_sub_distrib]
  ring

/-- The ordinary-variable monomial derivative formula includes the vanishing
case where the derivative order exceeds the exponent. -/
theorem iterate_pderiv_monomial {r : ℕ} (d : Fin (r+1) →₀ ℕ)
    (a : ℂ) (t : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r+1)))^[t] (MvPolynomial.monomial d a)=
      MvPolynomial.monomial (d-Finsupp.single 0 t)
        (a*((d 0).descFactorial t:ℂ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply',ih,MvPolynomial.pderiv_monomial]
      have he : (d-Finsupp.single 0 t)-Finsupp.single 0 1=
          d-Finsupp.single 0 (t+1) := by
        ext i
        by_cases hi : i=0
        · subst i
          simp only [Finsupp.coe_tsub,Pi.sub_apply,Finsupp.single_eq_same]
          omega
        · simp [hi]
      rw [he]
      congr 1
      simp only [Finsupp.coe_tsub,Pi.sub_apply,Finsupp.single_eq_same,
        Nat.descFactorial_succ,Nat.cast_mul]
      ring

theorem iterate_pderiv_sum {r : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin (r+1)) ℂ) (t : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r+1)))^[t] (∑ i∈s, P i)=
      ∑ i∈s, (MvPolynomial.pderiv (0 : Fin (r+1)))^[t] (P i) := by
  induction t with
  | zero => simp
  | succ t ih => simp only [Function.iterate_succ_apply',ih,map_sum]

theorem iterate_centeredEulerEnd_monomial {r : ℕ}
    (c : Fin r → ℂ) (M : Fin r → ℕ) (d : Fin (r+1) →₀ ℕ) (a : ℂ) (t : ℕ) :
    (centeredEulerEnd c M)^[t] (MvPolynomial.monomial d a)=
      MvPolynomial.monomial d
        ((∑ i, c i*((d i.succ:ℂ)-(M i:ℂ)))^t*a) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply',ih,centeredEulerEnd_monomial,pow_succ]
      congr 1
      ring

theorem iterate_centeredEulerEnd_sum {r : ℕ} {ι : Type*}
    (c : Fin r → ℂ) (M : Fin r → ℕ) (s : Finset ι)
    (P : ι → MvPolynomial (Fin (r+1)) ℂ) (t : ℕ) :
    (centeredEulerEnd c M)^[t] (∑ i∈s, P i)=
      ∑ i∈s, (centeredEulerEnd c M)^[t] (P i) := by
  induction t with
  | zero => simp
  | succ t ih => simp only [Function.iterate_succ_apply',ih,map_sum]

/-- Ordinary differentiation followed by all centered invariant directions. -/
def applyCenteredDerivatives {r q : ℕ} (c : Fin q → Fin r → ℂ)
    (M : Fin r → ℕ) (t₀ : ℕ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r+1)) ℂ) : MvPolynomial (Fin (r+1)) ℂ :=
  (List.finRange q).foldr (fun j Q => (centeredEulerEnd (c j) M)^[t j] Q)
    ((MvPolynomial.pderiv (0 : Fin (r+1)))^[t₀] P)

theorem fold_centeredEulerEnd_monomial {r q : ℕ}
    (c : Fin q → Fin r → ℂ) (M : Fin r → ℕ) (t : Fin q → ℕ)
    (d : Fin (r+1) →₀ ℕ) (a : ℂ) (l : List (Fin q)) :
    l.foldr (fun j Q => (centeredEulerEnd (c j) M)^[t j] Q)
        (MvPolynomial.monomial d a)=
      MvPolynomial.monomial d
        ((l.map (fun j => (∑ i, c j i*((d i.succ:ℂ)-(M i:ℂ)))^(t j))).prod*a) := by
  induction l with
  | nil => simp
  | cons j l ih =>
      rw [List.foldr_cons,ih,iterate_centeredEulerEnd_monomial]
      simp only [List.map_cons,List.prod_cons]
      congr 1
      ring

theorem applyCenteredDerivatives_monomial {r q : ℕ}
    (c : Fin q → Fin r → ℂ) (M : Fin r → ℕ) (t₀ : ℕ) (t : Fin q → ℕ)
    (d : Fin (r+1) →₀ ℕ) (a : ℂ) :
    applyCenteredDerivatives c M t₀ t (MvPolynomial.monomial d a)=
      MvPolynomial.monomial (d-Finsupp.single 0 t₀)
        (a*((d 0).descFactorial t₀:ℂ)*
          ∏ j, (∑ i, c j i*((d i.succ:ℂ)-(M i:ℂ)))^(t j)) := by
  rw [applyCenteredDerivatives,iterate_pderiv_monomial,fold_centeredEulerEnd_monomial]
  have hn (i : Fin r) : (0 : Fin (r+1))≠i.succ := (Fin.succ_ne_zero i).symm
  simp only [Finsupp.coe_tsub,Pi.sub_apply,Finsupp.single_apply,
    hn,if_false,tsub_zero]
  rw [←Fin.prod_univ_def]
  congr 1
  ring

theorem applyCenteredDerivatives_sum {r q : ℕ} {ι : Type*}
    (c : Fin q → Fin r → ℂ) (M : Fin r → ℕ) (t₀ : ℕ) (t : Fin q → ℕ)
    (s : Finset ι) (P : ι → MvPolynomial (Fin (r+1)) ℂ) :
    applyCenteredDerivatives c M t₀ t (∑ i∈s, P i)=
      ∑ i∈s, applyCenteredDerivatives c M t₀ t (P i) := by
  have hlist (l : List (Fin q)) (Q : ι → MvPolynomial (Fin (r+1)) ℂ) :
      l.foldr (fun j R => (centeredEulerEnd (c j) M)^[t j] R) (∑ i∈s, Q i)=
        ∑ i∈s, l.foldr (fun j R => (centeredEulerEnd (c j) M)^[t j] R) (Q i) := by
    induction l with
    | nil => simp
    | cons j l ih =>
        rw [List.foldr_cons,ih,iterate_centeredEulerEnd_sum]
        rfl
  unfold applyCenteredDerivatives
  rw [iterate_pderiv_sum,hlist]

theorem shiftedExponent_succ_cast {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (M : Fin r → ℕ) (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (lm : CoefficientIndex D S) (i : Fin r) :
    (shiftedExponent M lm i.succ:ℂ)=((lm.2:Fin r → ℤ) i:ℂ)+(M i:ℂ) := by
  rw [shiftedExponent_succ]
  have hnonneg : 0≤(lm.2:Fin r → ℤ) i+(M i:ℤ) := by
    have hh := (abs_le.mp (hS lm.2 lm.2.2 i)).1
    omega
  have hh := Int.toNat_of_nonneg hnonneg
  have hc : (((lm.2:Fin r → ℤ) i+(M i:ℤ)).toNat:ℂ)=
      (((lm.2:Fin r → ℤ) i+(M i:ℤ)):ℂ) := by exact_mod_cast hh
  simpa only [Int.cast_add,Int.cast_natCast] using hc

/-- Integral Euler eigenvalues for arbitrary integral torus directions. -/
def integerEulerValue {r : ℕ} (c : Fin r → ℤ) (v : Fin r → ℤ) : ℤ :=
  ∑ i, c i*v i

/-- Integral coefficients of the scalar logarithmic hyperplane direction. -/
def hyperplaneDirection {r : ℕ} (b : Fin r → ℤ) (k j : Fin r) : Fin r → ℤ :=
  fun i => (if i=j then b k else 0)-(if i=k then b j else 0)

theorem integerEulerValue_hyperplaneDirection {r : ℕ}
    (b : Fin r → ℤ) (k j : Fin r) (v : Fin r → ℤ) :
    integerEulerValue (hyperplaneDirection b k j) v=orthogonalMoment b k j v := by
  simp only [integerEulerValue,hyperplaneDirection,sub_mul,sum_sub_distrib,
    ite_mul,zero_mul]
  simp only [sum_ite_eq',mem_univ,if_true,orthogonalMoment]

theorem hyperplaneDirection_dot_self {r : ℕ}
    (b : Fin r → ℤ) (k j : Fin r) :
    (∑ i, b i*hyperplaneDirection b k j i)=0 := by
  simp only [hyperplaneDirection,mul_sub,sum_sub_distrib,mul_ite,mul_zero]
  simp only [sum_ite_eq',mem_univ,if_true]
  ring

theorem centered_eigenvalue_shifted {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (c : Fin r → ℤ) (M : Fin r → ℕ)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ)) (lm : CoefficientIndex D S) :
    (∑ i, (c i:ℂ)*((shiftedExponent M lm i.succ:ℂ)-(M i:ℂ)))=
      (integerEulerValue c lm.2:ℂ) := by
  simp_rw [shiftedExponent_succ_cast M hS lm,add_sub_cancel_right]
  simp only [integerEulerValue,Int.cast_sum,Int.cast_mul]

theorem eval_shifted_derivative_monomial {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (M : Fin r → ℕ)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (lm : CoefficientIndex D S) (a : ℂ) (t₀ : ℕ) (w : ℂ) :
    MvPolynomial.eval (Work.BW.ptC ℓ w)
        (MvPolynomial.monomial (shiftedExponent M lm-Finsupp.single 0 t₀) a)=
      a*w^((lm.1:ℕ)-t₀)*Complex.exp (w*∑ i, (M i:ℂ)*ℓ i)*
        Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i) := by
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succ]
  have hn (i : Fin r) : (0 : Fin (r+1))≠i.succ := (Fin.succ_ne_zero i).symm
  simp only [Work.BW.ptC,Fin.cons_zero,Fin.cons_succ,Finsupp.coe_tsub,
    Pi.sub_apply,Finsupp.single_apply,hn,if_false,tsub_zero,
    shiftedExponent_zero,if_true]
  have hp : (∏ i : Fin r, Complex.exp (w*ℓ i)^shiftedExponent M lm i.succ)=
      Complex.exp (w*∑ i, (M i:ℂ)*ℓ i)*
        Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i) := by
    simp_rw [←Complex.exp_nat_mul,shiftedExponent_succ_cast M hS lm]
    rw [←Complex.exp_sum,←Complex.exp_add]
    congr 1
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [hp]
  ring

/-- The mixed arithmetic moment function is the actual centered invariant
derivative of the translated polynomial, up to its nonvanishing shift factor. -/
theorem fAt_applyCenteredDerivatives {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (M : Fin r → ℕ)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (c : Fin (r-1) → Fin r → ℤ) (z : CoefficientIndex D S → ℤ)
    (t₀ : ℕ) (t : Fin (r-1) → ℕ) (w : ℂ) :
    Work.BW.fAt ℓ (applyCenteredDerivatives (fun j i => (c j i:ℂ)) M t₀ t
      (MvPolynomial.map (Int.castRingHom ℂ) (slabPolynomial M z))) w=
      Complex.exp (w*∑ i, (M i:ℂ)*ℓ i)*
        centeredMixedFunction ℓ z (fun j => integerEulerValue (c j)) t₀ t w := by
  rw [map_slabPolynomial]
  simp only [slabPolynomial,applyCenteredDerivatives_sum,
    applyCenteredDerivatives_monomial,shiftedExponent_zero,
    centered_eigenvalue_shifted _ M hS,Work.BW.fAt,map_sum]
  change (∑ lm, MvPolynomial.eval (Work.BW.ptC ℓ w)
    (MvPolynomial.monomial (shiftedExponent M lm-Finsupp.single 0 t₀)
      ((z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*
        ∏ j, (integerEulerValue (c j) lm.2:ℂ)^(t j))))=_
  simp_rw [eval_shifted_derivative_monomial ℓ M hS]
  simp only [centeredMixedFunction,mul_sum]
  apply sum_congr rfl
  intro lm _
  ring

/-- The finite integer kernel gives exact vanishing of actual centered
invariant derivatives of the nonzero translated polynomial. -/
theorem fAt_applyCenteredDerivatives_eq_zero_of_kernel {r D X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ) (hp : ∀ i, 0<p i)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (c : Fin (r-1) → Fin r → ℤ) (z : CoefficientIndex D S → ℤ)
    (hker : ∀ e : Work.BW.AuxEqnIdx r X T,
      ∑ lm, derivativeRow p (fun j => integerEulerValue (c j)) e lm*(z lm:ℚ)=0)
    (e : Work.BW.AuxEqnIdx r X T) :
    Work.BW.fAt (fun i => (Real.log (p i):ℂ))
      (applyCenteredDerivatives (fun j i => (c j i:ℂ)) M e.2.1.1 e.2.1.2
        (MvPolynomial.map (Int.castRingHom ℂ) (slabPolynomial M z))) e.1=0 := by
  rw [fAt_applyCenteredDerivatives _ M hS c z,
    centeredMixedFunction_eq_zero_of_kernel p hp z _ hker e,mul_zero]

/-- Scalar shifts of an endomorphism preserve vanishing of all lower
iterates under a linear functional. No commutation assumption is needed. -/
theorem linear_functional_iterate_shift_zero {V : Type*}
    [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V) (shift : ℂ)
    (F : V →ₗ[ℂ] ℂ) (v : V) (n : ℕ)
    (h : ∀ k≤n, F (A^[k] v)=0) :
    F ((A+shift • 1 : Module.End ℂ V)^[n] v)=0 := by
  induction n generalizing v with
  | zero => simpa using h 0 (by omega)
  | succ n ih =>
      have hA : ∀ k≤n, F (A^[k] (A v))=0 := by
        intro k hk
        rw [←Function.iterate_succ_apply]
        exact h (k+1) (by omega)
      have hv : ∀ k≤n, F (A^[k] v)=0 := fun k hk => h k (by omega)
      rw [←Module.End.pow_apply,pow_succ,Module.End.mul_apply]
      simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
        map_add,map_smul]
      rw [Module.End.pow_apply,Module.End.pow_apply,ih (A v) hA,ih v hv]
      simp

def foldIterates {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : ι → Module.End ℂ V) (t : ι → ℕ) (l : List ι) (v : V) : V :=
  l.foldr (fun j x => (A j)^[t j] x) v

theorem foldIterates_update_of_not_mem {ι V : Type*}
    [AddCommGroup V] [Module ℂ V] (A : ι → Module.End ℂ V)
    (t : ι → ℕ) (l : List ι) (v : V) (j : ι) (k : ℕ) (hj : j∉l) :
    foldIterates A (Function.update t j k) l v=foldIterates A t l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      have hij : i≠j := by intro he; subst i; simp at hj
      have htail : j∉l := fun hmem => hj (List.mem_cons_of_mem i hmem)
      simp only [foldIterates,List.foldr_cons,Function.update_of_ne hij]
      exact congrArg ((A i)^[t i]) (ih htail)

/-- Simultaneous lower-order vanishing is unchanged when each direction is
shifted by a scalar. This transfers the centered jets back to genuine Euler
derivations without introducing any binomial or factorial loss. -/
theorem linear_functional_fold_shift_zero {ι V : Type*}
    [AddCommGroup V] [Module ℂ V] (A : ι → Module.End ℂ V) (shift : ι → ℂ)
    (t : ι → ℕ) (l : List ι) (hl : l.Nodup) (F : V →ₗ[ℂ] ℂ) (v : V)
    (h : ∀ u : ι → ℕ, (∀ i∈l, u i≤t i) → F (foldIterates A u l v)=0) :
    F (foldIterates (fun i => A i+shift i • 1) t l v)=0 := by
  induction l generalizing F with
  | nil => simpa only [foldIterates,List.foldr_nil] using h (fun _ => 0) (by simp)
  | cons j l ih =>
      have hj : j∉l := (List.nodup_cons.mp hl).1
      have htail : l.Nodup := (List.nodup_cons.mp hl).2
      change F ((A j+shift j • 1 : Module.End ℂ V)^[t j]
        (foldIterates (fun i => A i+shift i • 1) t l v))=0
      apply linear_functional_iterate_shift_zero
      intro k hk
      let F' : V →ₗ[ℂ] ℂ := F.comp ((A j)^k)
      have hlow (u : ι → ℕ) (hu : ∀ i∈l, u i≤t i) :
          F' (foldIterates A u l v)=0 := by
        have hb : ∀ i∈j::l, Function.update u j k i≤t i := by
          intro i hi
          rcases List.mem_cons.mp hi with he | hi
          · subst i
            simpa only [Function.update_self] using hk
          · have hij : i≠j := by intro he; subst i; exact hj hi
            simpa only [Function.update_of_ne hij] using hu i hi
        have hh := h (Function.update u j k) hb
        change F ((A j)^[Function.update u j k j]
          (foldIterates A (Function.update u j k) l v))=0 at hh
        rw [Function.update_self,foldIterates_update_of_not_mem A u l v j k hj] at hh
        simpa only [F',LinearMap.comp_apply,Module.End.pow_apply] using hh
      have hh := ih htail F' hlow
      simpa only [F',LinearMap.comp_apply,Module.End.pow_apply] using hh

/-- Ordinary differentiation followed by genuine, uncentered Euler
derivations in all specified torus directions. -/
def applyEulerDerivatives {r q : ℕ} (c : Fin q → Fin r → ℂ)
    (t₀ : ℕ) (t : Fin q → ℕ) (P : MvPolynomial (Fin (r+1)) ℂ) :
    MvPolynomial (Fin (r+1)) ℂ :=
  foldIterates (fun j => Work.BW.TC.eulerEnd (c j)) t (List.finRange q)
    ((MvPolynomial.pderiv (0 : Fin (r+1)))^[t₀] P)

theorem eval_applyEulerDerivatives_eq_zero_of_centered {r q : ℕ}
    (c : Fin q → Fin r → ℂ) (M : Fin r → ℕ) (t₀ : ℕ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r+1)) ℂ) (x : Fin (r+1) → ℂ)
    (h : ∀ u : Fin q → ℕ, (∀ j, u j≤t j) →
      MvPolynomial.eval x (applyCenteredDerivatives c M t₀ u P)=0) :
    MvPolynomial.eval x (applyEulerDerivatives c t₀ t P)=0 := by
  let F : MvPolynomial (Fin (r+1)) ℂ →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval x).toLinearMap
  have hshift (j : Fin q) : centeredEulerEnd (c j) M+
      (∑ i, c j i*(M i:ℂ)) • 1=Work.BW.TC.eulerEnd (c j) := by
    exact sub_add_cancel _ _
  have hh := linear_functional_fold_shift_zero
    (fun j => centeredEulerEnd (c j) M) (fun j => ∑ i, c j i*(M i:ℂ))
    t (List.finRange q) (List.nodup_finRange q) F
    ((MvPolynomial.pderiv (0 : Fin (r+1)))^[t₀] P) (by
      intro u hu
      exact h u (fun j => hu j (List.mem_finRange j)))
  simp only [hshift] at hh
  exact hh

theorem iterate_pderiv_euler_commute {r : ℕ} (c : Fin r → ℂ)
    (P : MvPolynomial (Fin (r+1)) ℂ) (t₀ t : ℕ) :
    (MvPolynomial.pderiv (0 : Fin (r+1)))^[t₀]
        ((Work.BW.TC.eulerEnd c)^[t] P)=
      (Work.BW.TC.eulerEnd c)^[t]
        ((MvPolynomial.pderiv (0 : Fin (r+1)))^[t₀] P) := by
  have hh := congrArg (fun F : Module.End ℂ (MvPolynomial (Fin (r+1)) ℂ) => F P)
    (((Work.BW.TC.commute_d0_euler c).pow_pow t₀ t).eq)
  have hd : (Work.BW.TC.d0 : MvPolynomial (Fin (r+1)) ℂ →
      MvPolynomial (Fin (r+1)) ℂ)=MvPolynomial.pderiv 0 := by
    funext Q
    exact Work.BW.TC.d0_apply Q
  simpa only [Module.End.mul_apply,Module.End.pow_apply,hd] using hh

theorem iterate_pderiv_fold_euler {r q : ℕ} (c : Fin q → Fin r → ℂ)
    (P : MvPolynomial (Fin (r+1)) ℂ) (t₀ : ℕ) (t : Fin q → ℕ)
    (l : List (Fin q)) :
    (MvPolynomial.pderiv (0 : Fin (r+1)))^[t₀]
        (foldIterates (fun j => Work.BW.TC.eulerEnd (c j)) t l P)=
      foldIterates (fun j => Work.BW.TC.eulerEnd (c j)) t l
        ((MvPolynomial.pderiv (0 : Fin (r+1)))^[t₀] P) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
      change (MvPolynomial.pderiv (0 : Fin (r+1)))^[t₀]
          ((Work.BW.TC.eulerEnd (c j))^[t j]
            (foldIterates (fun j => Work.BW.TC.eulerEnd (c j)) t l P))=_
      rw [iterate_pderiv_euler_commute,ih]
      rfl

theorem applyDer_eq_applyEulerDerivatives {r q : ℕ}
    (c : Fin q → Fin r → ℤ) (t₀ : ℕ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r+1)) ℂ) :
    Work.BW.applyDer (fun j i => (c j i:ℚ)) t₀ t P=
      applyEulerDerivatives (fun j i => (c j i:ℂ)) t₀ t P := by
  have he (j : Fin q) : Work.BW.eulerDer (fun i => (c j i:ℚ))=
      (Work.BW.TC.eulerEnd (fun i => (c j i:ℂ)) :
        MvPolynomial (Fin (r+1)) ℂ → MvPolynomial (Fin (r+1)) ℂ) := by
    funext Q
    rw [Work.BW.TC.eulerEnd_apply]
    simp only [Work.BW.eulerDer,Rat.cast_intCast]
  unfold Work.BW.applyDer
  simp_rw [he]
  exact iterate_pderiv_fold_euler (fun j i => (c j i:ℂ)) P t₀ t (List.finRange q)

/-- All uncentered invariant derivatives in the checked Baker–Wüstholz
interface vanish on the original interpolation grid. Centering introduces
no extra derivative order and no multiplicative constant. -/
theorem fAt_applyDer_eq_zero_of_kernel {r D X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ) (hp : ∀ i, 0<p i)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (c : Fin (r-1) → Fin r → ℤ) (z : CoefficientIndex D S → ℤ)
    (hker : ∀ e : Work.BW.AuxEqnIdx r X T,
      ∑ lm, derivativeRow p (fun j => integerEulerValue (c j)) e lm*(z lm:ℚ)=0)
    (e : Work.BW.AuxEqnIdx r X T) :
    Work.BW.fAt (fun i => (Real.log (p i):ℂ))
      (Work.BW.applyDer (fun j i => (c j i:ℚ)) e.2.1.1 e.2.1.2
        (MvPolynomial.map (Int.castRingHom ℂ) (slabPolynomial M z))) e.1=0 := by
  rw [applyDer_eq_applyEulerDerivatives]
  apply eval_applyEulerDerivatives_eq_zero_of_centered _ M
  intro u hu
  have hsum : (∑ j, u j)≤∑ j, e.2.1.2 j := sum_le_sum (fun j _ => hu j)
  let e' : Work.BW.AuxEqnIdx r X T :=
    ⟨e.1,⟨(e.2.1.1,u),by
      change e.2.1.1+∑ j, u j≤T
      exact (Nat.add_le_add_left hsum _).trans e.2.2⟩⟩
  exact fAt_applyCenteredDerivatives_eq_zero_of_kernel p M hp hS c z hker e'

end Laguerre.Slab
