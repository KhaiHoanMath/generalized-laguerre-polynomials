import Laguerre.JetTraceDuality

/-!
# Complementary primal and dual Hermite jet rows

For an even clearing degree `D`, a full jet row is a Taylor order `ℓ`
and a Hermite basis power `i` of the same parity. The rows with
`ℓ+i≤D` are precisely the leading coordinates of admissible weighted
monomials. The complementary rows give the numerator monomials of the
trace-dual differentials. All support and parity statements here are
proved by finite arithmetic.
-/

namespace Laguerre.JetDuality

abbrev FullRow (b D : ℕ) := Fin (D+2) × Fin b

def rowPower {b D : ℕ} (r : FullRow b D) : ℕ :=
  2*r.2.val+r.1.val%2

def GoodRow {b D : ℕ} (r : FullRow b D) : Prop :=
  r.1.val+rowPower r≤D

instance {b D : ℕ} : DecidablePred (@GoodRow b D) := fun _ =>
  inferInstanceAs (Decidable (_≤_))

theorem rowPower_lt {b D : ℕ} (r : FullRow b D) : rowPower r<2*b := by
  have := r.2.isLt
  have := Nat.mod_lt r.1.val (by decide : 0<2)
  dsimp [rowPower]
  omega

theorem time_add_rowPower_even {b D : ℕ} (r : FullRow b D) :
    Even (r.1.val+rowPower r) := by
  apply Nat.even_iff.mpr
  dsimp [rowPower]
  omega

theorem row_eq_of_time_power {b D : ℕ} {r s : FullRow b D}
    (ht : r.1.val=s.1.val) (hp : rowPower r=rowPower s) : r=s := by
  apply Prod.ext
  · exact Fin.ext ht
  · apply Fin.ext
    dsimp [rowPower] at hp
    omega

/-- The parameter exponent of the weighted monomial with this leading
full-jet row. -/
def primalParameterPower {b D : ℕ} (r : {r : FullRow b D // GoodRow r}) : ℕ :=
  (D-(r.val.1.val+rowPower r.val))/2

theorem primal_weight_identity {b D : ℕ} (hD : Even D)
    (r : {r : FullRow b D // GoodRow r}) :
    rowPower r.val+2*primalParameterPower r+r.val.1.val=D := by
  have hg := r.property
  have he := time_add_rowPower_even r.val
  rcases hD with ⟨d,hd⟩
  rcases he with ⟨e,he⟩
  dsimp [GoodRow] at hg
  dsimp [primalParameterPower]
  omega

theorem primalParameterPower_lt {b D : ℕ} (hD : Even D)
    (r : {r : FullRow b D // GoodRow r}) : primalParameterPower r<D+1 := by
  have := primal_weight_identity hD r
  omega

/-- The clearing exponent in the complementary dual monomial. -/
def dualClearingPower {b D : ℕ} (r : {r : FullRow b D // ¬GoodRow r}) : ℕ :=
  D+1-r.val.1.val

/-- The root-coordinate exponent in the complementary dual monomial. -/
def dualRootPower {b D : ℕ} (r : {r : FullRow b D // ¬GoodRow r}) : ℕ :=
  2*b-1-rowPower r.val

theorem dualClearingPower_add_time {b D : ℕ}
    (r : {r : FullRow b D // ¬GoodRow r}) :
    dualClearingPower r+r.val.1.val=D+1 := by
  have := r.val.1.isLt
  dsimp [dualClearingPower]
  omega

theorem dualRootPower_add_rowPower {b D : ℕ}
    (r : {r : FullRow b D // ¬GoodRow r}) :
    dualRootPower r+rowPower r.val=2*b-1 := by
  have := rowPower_lt r.val
  dsimp [dualRootPower]
  omega

theorem dualRootPower_lt {b D : ℕ}
    (r : {r : FullRow b D // ¬GoodRow r}) : dualRootPower r<2*b := by
  have := dualRootPower_add_rowPower r
  have := r.val.2.isLt
  omega

/-- Every dual numerator has total degree at most `n-2`. This is the
finite algebraic source of the one-order zero of `W/C_Z` at infinity. -/
theorem dual_totalDegree_le {b D : ℕ} (hD : Even D)
    (r : {r : FullRow b D // ¬GoodRow r}) :
    dualClearingPower r+dualRootPower r≤2*b-2 := by
  have ht := dualClearingPower_add_time r
  have hp := dualRootPower_add_rowPower r
  have hg := r.property
  have he := time_add_rowPower_even r.val
  have hb := r.val.2.isLt
  dsimp [GoodRow] at hg
  rcases hD with ⟨d,hd⟩
  rcases he with ⟨e,he⟩
  omega

theorem dual_totalDegree_even {b D : ℕ} (hD : Even D)
    (r : {r : FullRow b D // ¬GoodRow r}) :
    Even (dualClearingPower r+dualRootPower r) := by
  have ht := dualClearingPower_add_time r
  have hp := dualRootPower_add_rowPower r
  have he := time_add_rowPower_even r.val
  have hb := r.val.2.isLt
  apply Nat.even_iff.mpr
  rcases hD with ⟨d,hd⟩
  rcases he with ⟨e,he⟩
  omega

/-- Convert the low-total-degree cleared numerator back to a genuine
polynomial in the root coordinate and the original parameter. -/
def dualParameterPower {b D : ℕ} (r : {r : FullRow b D // ¬GoodRow r}) : ℕ :=
  (2*b-2-(dualClearingPower r+dualRootPower r))/2

theorem dual_weight_identity {b D : ℕ} (hD : Even D)
    (r : {r : FullRow b D // ¬GoodRow r}) :
    dualRootPower r+2*dualParameterPower r+dualClearingPower r=2*b-2 := by
  have hle := dual_totalDegree_le hD r
  have he := dual_totalDegree_even hD r
  have hb := r.val.2.isLt
  rcases he with ⟨e,he⟩
  dsimp [dualParameterPower]
  omega

/-- Distinct complementary rows give distinct dual numerator monomials. -/
theorem dual_monomial_injective {b D : ℕ} :
    Function.Injective (fun r : {r : FullRow b D // ¬GoodRow r} =>
      (dualRootPower r,dualClearingPower r)) := by
  intro r s h
  have hp := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  dsimp only at hp ht
  have hrt := dualClearingPower_add_time r
  have hst := dualClearingPower_add_time s
  have hrp := dualRootPower_add_rowPower r
  have hsp := dualRootPower_add_rowPower s
  apply Subtype.ext
  exact row_eq_of_time_power (by omega) (by omega)

/-- A numerical ordering for the complementary triangular trace block:
Taylor order decreases, then Hermite basis power increases. -/
def dualRank {b D : ℕ} (r : FullRow b D) : ℕ :=
  (D+1-r.1.val)*(2*b)+rowPower r

theorem dualRank_le_cases {b D : ℕ} {r s : FullRow b D}
    (h : dualRank r≤dualRank s) :
    s.1.val<r.1.val ∨ s.1.val=r.1.val ∧ rowPower r≤rowPower s := by
  have hri := rowPower_lt r
  have hsi := rowPower_lt s
  have hrt : (D+1-r.1.val)+r.1.val=D+1 := by have := r.1.isLt; omega
  have hst : (D+1-s.1.val)+s.1.val=D+1 := by have := s.1.isLt; omega
  dsimp [dualRank] at h
  by_cases ht : s.1.val<r.1.val
  · exact Or.inl ht
  · right
    have he : s.1.val=r.1.val := by
      by_contra hne
      have he' : D+1-s.1.val+1≤D+1-r.1.val := by omega
      have hm := Nat.mul_le_mul_right (2*b) he'
      nlinarith
    exact ⟨he,by rw [he] at h; omega⟩

end Laguerre.JetDuality
