import Laguerre.Applications
import Laguerre.IntegralTraces

/-!
# The integral Appell resultants

The modular factorizations give a specialization of the integral
subset-trace polynomial, including multiplicities. This file transfers
the two nonvanishing results from the prime field to the integer
Sylvester determinants.
-/

namespace Laguerre.Appell

open Polynomial

private instance : Fact (Nat.Prime 17903) := ⟨certificate_prime⟩

/-- Remove the empty and full subsets from the subset-trace polynomial
of a monic polynomial of positive degree `n`. -/
noncomputable def properIntegralTrace {A : Type*} [CommRing A] (n : ℕ) (P : A[X]) : A[X] :=
  integralSubsetTrace n P /ₘ (X * (X + C (P.coeff (n-1))))

theorem map_properIntegralTrace {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ) (P : A[X]) :
    (properIntegralTrace n P).map φ = properIntegralTrace n (P.map φ) := by
  simp [properIntegralTrace, map_divByMonic φ (monic_X.mul (monic_X_add_C _)),
    map_integralSubsetTrace, coeff_map]

private def completePartition {A : Type*} (r : List A) : Prop :=
  r.sublists.Perm ([] :: r :: r.sublists.filter (fun s => 0 < s.length && s.length < r.length))

private theorem quartic_partition : completePartition quarticRoots := by
  unfold completePartition
  decide +kernel

private theorem sextic_partition : completePartition sexticRoots := by
  unfold completePartition
  decide +kernel

private theorem trace_of_partition {A : Type*} [CommRing A] {r : List A}
    (h : completePartition r) :
    subsetTracePoly (r : Multiset A) = (X * (X - C r.sum)) * scaledTraces 1 r := by
  change r.sublists.Perm _ at h
  have hprod := (((List.sublists_perm_sublists' r).symm.trans h).map (fun u : List A => (X : A[X]) - C u.sum)).prod_eq
  simpa [subsetTracePoly, Multiset.powerset_coe, scaledTraces, properTraces,
    List.map_map, Function.comp_def, mul_assoc] using hprod

private theorem proper_of_split {A : Type*} [CommRing A] {P : A[X]} {r : List A}
    (hn : 0 < r.length) (h : completePartition r) (hP : P = (r.map fun a => X - C a).prod) :
    properIntegralTrace r.length P = scaledTraces 1 r := by
  let t : Multiset A := r
  have he : P = (t.map fun a => X - C a).prod := hP
  have htotal : P.coeff (r.length-1) = -r.sum := by
    rw [he]
    exact multiset_prod_X_sub_C_coeff_card_pred t hn
  have hU : integralSubsetTrace r.length P = subsetTracePoly t := by
    rw [he]
    exact integralSubsetTrace_multiset t
  rw [properIntegralTrace, htotal, hU, show t = (r : Multiset A) from rfl,
    trace_of_partition h, map_neg, ← sub_eq_add_neg,
    mul_divByMonic_cancel_left _ (monic_X.mul (monic_X_sub_C _))]

private theorem scaled_comp {A : Type*} [CommRing A] (a : A) (r : List A) :
    (scaledTraces 1 r).comp (C a * X) = scaledTraces a r := by
  simp [scaledTraces, list_prod_comp, List.map_map, Function.comp_def]

theorem scaledTraces_degree {K : Type*} [Field K] (a : K) (ha : a ≠ 0) (r : List K) :
    (scaledTraces a r).natDegree = (properTraces r).length := by
  have deg (x : K) : (C a * X - C x).natDegree = 1 := by
    simpa [sub_eq_add_neg] using (natDegree_linear (b := -x) ha)
  suffices aux : ∀ l : List K, let p := (l.map (fun x => C a * X - C x)).prod
    p ≠ 0 ∧ p.natDegree = l.length from (aux _).2
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (C a * X - C x) ≠ 0 := by
      intro h
      have hd := deg x
      rw [h, natDegree_zero] at hd
      contradiction
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact ⟨mul_ne_zero hx ih.1, by rw [natDegree_mul hx ih.1, deg, ih.2, Nat.add_comm]⟩

/-- The polynomial falling factorial in its first argument. -/
def falling {A : Type*} [CommRing A] (N : A) : ℕ → A
  | 0 => 1
  | k+1 => (N-k) * falling N k

theorem map_falling {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (N : A) (k : ℕ) : φ (falling N k) = falling (φ N) k := by
  induction k with
  | zero => simp [falling]
  | succ k ih => simp [falling, ih]

theorem falling_cast {A : Type*} [CommRing A] (n k : ℕ) :
    falling (n : A) k = (n.descFactorial k : A) := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hk : k ≤ n
    · rw [Nat.cast_sub hk]
    · simp [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hk)]

/-- The residual with the size parameter now an indeterminate. -/
noncomputable def residualFamily {A : Type*} [CommRing A] (N : A) (m : ℕ) (c : A) : A[X] :=
  ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
    C (falling N (i+j) * (m.choose i : A) * (m.choose j : A) *
      (-1) ^ (i+j) * c ^ j) * X ^ (2*m-(i+j))

theorem residualFamily_cast {A : Type*} [CommRing A] (n m : ℕ) (c : A) :
    residualFamily (n : A) m c = residual n m c := by
  simp [residualFamily, residual, falling_cast]

theorem map_residualFamily {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (N : A) (m : ℕ) (c : A) :
    (residualFamily N m c).map φ = residualFamily (φ N) m (φ c) := by
  simp only [residualFamily, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  simp only [map_mul φ, map_pow φ, map_falling φ, map_natCast φ, map_neg φ, map_one φ]

/-- The proper subset-trace polynomial after the change of variable
`Z = a * X`. -/
noncomputable def traceAtScale {A : Type*} [CommRing A] (N : A) (m : ℕ) (c a : A) : A[X] :=
  (properIntegralTrace (2*m) (residualFamily N m c)).comp (C a * X)

theorem map_traceAtScale {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (N : A) (m : ℕ) (c a : A) :
    (traceAtScale N m c a).map φ = traceAtScale (φ N) m (φ c) (φ a) := by
  simp [traceAtScale, map_comp, map_properIntegralTrace, map_residualFamily]

private theorem quartic_scaled (a : F) :
    traceAtScale 11 2 2 a = scaledTraces a quarticRoots := by
  have h := proper_of_split (r := quarticRoots) (by decide) quartic_partition quartic_factorization
  have hf := residualFamily_cast (A := F) 11 2 2
  change residualFamily 11 2 (2 : F) = _ at hf
  rw [traceAtScale, hf, ← scaled_comp a]
  exact congrArg (fun f : F[X] => f.comp (C a * X)) h

private theorem sextic_scaled (a : F) :
    traceAtScale 11 3 2 a = scaledTraces a sexticRoots := by
  have h := proper_of_split (r := sexticRoots) (by decide) sextic_partition sextic_factorization
  have hf := residualFamily_cast (A := F) 11 3 2
  change residualFamily 11 3 (2 : F) = _ at hf
  rw [traceAtScale, hf, ← scaled_comp a]
  exact congrArg (fun f : F[X] => f.comp (C a * X)) h

/-- The Sylvester determinant of the two obstruction polynomials, using
their generic degrees 14 and 62 so that specialization is unconditional. -/
noncomputable def obstruction {A : Type*} [CommRing A] (N c : A) (k l : ℕ) : A :=
  (traceAtScale N 2 c ((c+1)*k)).resultant (traceAtScale N 3 c ((c+1)*l)) 14 62

theorem map_obstruction {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (N c : A) (k l : ℕ) :
    φ (obstruction N c k l) = obstruction (φ N) (φ c) k l := by
  unfold obstruction
  rw [← resultant_map_map]
  rw [map_traceAtScale φ, map_traceAtScale φ]
  have h (t : ℕ) : φ ((c+1)*t) = (φ c+1)*t := by simp
  rw [h k, h l]

private theorem obstruction_mod_nonzero :
    obstruction (11 : F) 2 2 3 ≠ 0 ∧ obstruction (11 : F) 2 1 2 ≠ 0 := by
  have hq : ∀ a : F, a ≠ 0 → (scaledTraces a quarticRoots).natDegree = 14 :=
    fun a ha => (scaledTraces_degree a ha _).trans (by decide +kernel)
  have hs : ∀ a : F, a ≠ 0 → (scaledTraces a sexticRoots).natDegree = 62 :=
    fun a ha => (scaledTraces_degree a ha _).trans (by decide +kernel)
  have h := specialized_resultants_ne_zero
  unfold obstruction
  rw [quartic_scaled, sextic_scaled, quartic_scaled, sextic_scaled]
  rw [show (2+1 : F)*(↑(2 : ℕ) : F) = 6 by decide,
    show (2+1 : F)*(↑(3 : ℕ) : F) = 9 by decide,
    show (2+1 : F)*(↑(1 : ℕ) : F) = 3 by decide]
  simpa only [hq 6 (by decide), hq 3 (by decide), hs 9 (by decide), hs 6 (by decide)] using h

/-- Both integral resultants are nonzero at the paper's test point. -/
theorem integer_obstructions_nonzero :
    obstruction (11 : ℤ) 2 2 3 ≠ 0 ∧ obstruction (11 : ℤ) 2 1 2 ≠ 0 := by
  have transfer (k l : ℕ) (h : obstruction (11 : F) 2 k l ≠ 0) :
      obstruction (11 : ℤ) 2 k l ≠ 0 := by
    intro hz
    have he := congrArg (Int.castRingHom F) hz
    simp only [map_obstruction, map_ofNat, map_zero] at he
    exact h he
  exact ⟨transfer _ _ obstruction_mod_nonzero.1, transfer _ _ obstruction_mod_nonzero.2⟩

/-- The polynomials `D₀,D₁ ∈ ℤ[N,c]` in the two-scale Appell argument are nonzero. -/
theorem universal_obstructions_nonzero :
    let N := MvPolynomial.X (R := ℤ) (0 : Fin 2)
    let c := MvPolynomial.X (R := ℤ) (1 : Fin 2)
    obstruction N c 2 3 ≠ 0 ∧ obstruction N c 1 2 ≠ 0 := by
  let φ : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval ![11, 2]
  have transfer (k l : ℕ) (h : obstruction (11 : ℤ) 2 k l ≠ 0) :
      obstruction (MvPolynomial.X (R := ℤ) (0 : Fin 2)) (MvPolynomial.X 1) k l ≠ 0 := by
    intro hz
    have he := congrArg φ hz
    simp only [map_obstruction, map_zero, φ, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at he
    exact h he
  exact ⟨transfer _ _ integer_obstructions_nonzero.1, transfer _ _ integer_obstructions_nonzero.2⟩

end Laguerre.Appell
