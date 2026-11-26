import Laguerre.Fibers
import Laguerre.SmallDegree

/-!
# The four degenerate Laguerre fibers

The reciprocal symmetry of the two negative-integer indices gives all
four residual polynomials without dividing by a factorial. The
identities therefore remain valid in every residue characteristic.
-/
namespace Laguerre
open Polynomial

/-- Interchanging the two integral indices removes exactly the displayed
power of the variable. This identity also holds in positive characteristic. -/
theorem H_negative_fiber {R : Type*} [CommRing R] (n m : ℕ) (hm : m ≤ n) :
    H n (-(m : R)) = X^(n-m) * H m (-(n : R)) := by
  ext j
  rw [coeff_X_pow_mul']
  split_ifs with hj
  · by_cases hjn : j ≤ n
    · let k := n-j
      have hk : k ≤ m := by dsimp [k]; omega
      have hnk : k ≤ n := Nat.sub_le .. 
      have hj' : j = n-k := by dsimp [k]; omega
      have hj'' : j-(n-m) = m-k := by dsimp [k]; omega
      rw [hj'', hj', coeff_H_desc _ _ _ hnk, coeff_H_desc _ _ _ hk,
        rising_neg_nat, rising_neg_nat, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      ring
    · simp [coeff_H, Nat.choose_eq_zero_of_lt (show n < j by omega),
        Nat.choose_eq_zero_of_lt (show m < j-(n-m) by omega)]
  · have h : m < n-j := by omega
    simp [coeff_H, rising_neg_nat, Nat.descFactorial_eq_zero_iff_lt.mpr h]

/-- The cubic residual after removing the origin. -/
theorem third_fiber_residual {R : Type*} [CommRing R] (n : ℕ) (hn : 3 ≤ n) :
    H n (-(3 : R)) = X^(n-3) *
      ((X-C (n:R))^3 - C (3*(n:R))*(X-C (n:R)) - C (2*(n:R))) := by
  rw [← Nat.cast_ofNat (R := R) (n := 3), H_negative_fiber n 3 hn]
  congr 1
  simp [H, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, rising, Nat.choose]
  simp only [C_ofNat]
  ring

/-- The quadratic residual takes the form (X-n)²-n. -/
theorem second_fiber_residual {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    H n (-(2 : R)) = X^(n-2) * ((X-C (n:R))^2 - C (n:R)) := by
  rw [← Nat.cast_ofNat (R := R) (n := 2), H_negative_fiber n 2 hn, H_two]
  simp [C_ofNat]
  ring

/-- The linear residual is X-n. -/
theorem first_fiber_residual {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    H n (-(1 : R)) = X^(n-1) * (X-C (n:R)) := by
  simpa [sub_eq_add_neg] using (H_negative_fiber (R := R) n 1 hn)


private theorem isRoot_negative_nextCoeff {K : Type*} [Field K] {g : K[X]}
    (hm : g.Monic) (h1 : g.natDegree = 1) : g.IsRoot (-g.nextCoeff) := by
  have hn : g.nextCoeff = g.coeff 0 := by simp [nextCoeff, h1]
  rw [hn, IsRoot, hm.eq_X_add_C h1]
  simp

/-- In residual degree at most three, a divisor trace is the empty trace,
the full trace, one root, or the complement of one root. The argument
works in a finite field without passing to its splitting field. -/
theorem traces_of_low_degree_divisor {K : Type*} [Field K] (k : ℕ) {f R : K[X]}
    (hf : f.Monic) (hR : R.Monic) (hd : f ∣ X^k * R) (hdeg : R.natDegree ≤ 3) :
    let z := -f.nextCoeff
    let total := -R.nextCoeff
    z = 0 ∨ z = total ∨ R.IsRoot z ∨ R.IsRoot (total-z) := by
  obtain ⟨g, hg, hd, he⟩ := nextCoeff_residual_divisor k hf hd
  obtain ⟨h, hh⟩ := hd
  have hhm : h.Monic := hg.of_mul_monic_left (hh ▸ hR)
  have hdeg' : g.natDegree+h.natDegree ≤ 3 := by
    rw [hh, natDegree_mul hg.ne_zero hhm.ne_zero] at hdeg
    exact hdeg
  have hs : R.nextCoeff = g.nextCoeff+h.nextCoeff := by rw [hh, hg.nextCoeff_mul hhm]
  dsimp only
  rw [← he]
  by_cases hg0 : g.natDegree = 0
  · left
    rw [eq_one_of_monic_natDegree_zero hg hg0]
    simp [nextCoeff]
  by_cases hh0 : h.natDegree = 0
  · right; left
    rw [eq_one_of_monic_natDegree_zero hhm hh0] at hh
    simp [hh]
  by_cases hg1 : g.natDegree = 1
  · right; right; left
    rw [hh, IsRoot, eval_mul, (isRoot_negative_nextCoeff hg hg1).eq_zero, zero_mul]
  · right; right; right
    have hh1 : h.natDegree = 1 := by omega
    rw [hs, show -(g.nextCoeff+h.nextCoeff) - -g.nextCoeff = -h.nextCoeff by ring,
      hh, IsRoot, eval_mul, (isRoot_negative_nextCoeff hhm hh1).eq_zero, mul_zero]


/-- The four integral expressions used as annihilators in Theorem 2.15. -/
def fiberAnnihilator {R : Type*} [CommRing R] (n : R) (z : R) : ℕ → R
  | 0 => z
  | 1 => z*(z-n)
  | 2 => z*(z-2*n)*((z-n)^2-n)
  | _+3 =>
    let r := fun x : R => (x-n)^3-3*n*(x-n)-2*n;
    -(z*(z-3*n)*r z*r (3*n-z))

theorem nextCoeff_H {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (s : R) :
    (H n s).nextCoeff = n*s := by
  cases n with
  | zero => simp [nextCoeff]
  | succ n =>
    rw [nextCoeff_of_natDegree_pos (by simp), natDegree_H, coeff_H_desc (n+1) 1 s (by omega)]
    simp

/-- At any of the four special fibers the uncentered trace of an
arbitrary monic divisor satisfies its indicated annihilator, over any field. -/
theorem four_fiber_trace_zero {K : Type*} [Field K] (n i : ℕ) (hin : i ≤ n)
    (hi : i ≤ 3) {f : K[X]} (hf : f.Monic) (hd : f ∣ H n (-(i : K))) :
    fiberAnnihilator (n : K) (-f.nextCoeff) i = 0 := by
  rw [H_negative_fiber n i hin] at hd
  have := traces_of_low_degree_divisor (n-i) hf (monic_H i (-(n:K))) hd (by simpa using hi)
  dsimp only at this
  rw [nextCoeff_H] at this
  generalize -f.nextCoeff = z at this ⊢
  interval_cases i
  · simpa [fiberAnnihilator, IsRoot] using this
  · simp [IsRoot] at this
    rcases this with h|h|h|h
    · simp [fiberAnnihilator, h]
    · rw [h]; dsimp [fiberAnnihilator]; ring
    · dsimp [fiberAnnihilator]; linear_combination z*h
    · dsimp [fiberAnnihilator]; linear_combination -(z-n)*h
  · simp only [IsRoot, H_two, eval_add, eval_pow, eval_X, eval_C, eval_mul] at this
    push_cast at this
    rcases this with h|h|h|h
    · simp [fiberAnnihilator, h]
    · rw [h]; dsimp [fiberAnnihilator]; ring
    · dsimp [fiberAnnihilator]; linear_combination z*(z-2*n)*h
    · dsimp [fiberAnnihilator]; linear_combination z*(z-2*n)*h
  · simp only [IsRoot, eval_H_three] at this
    push_cast at this
    rcases this with h|h|h|h
    · simp [fiberAnnihilator, h]
    · rw [h]; dsimp [fiberAnnihilator]; ring
    · dsimp [fiberAnnihilator]; linear_combination -z*(z-3*n)*((3*n-z-n)^3-3*n*(3*n-z-n)-2*n)*h
    · dsimp [fiberAnnihilator]; linear_combination -z*(z-3*n)*((z-n)^3-3*n*(z-n)-2*n)*h

end Laguerre
