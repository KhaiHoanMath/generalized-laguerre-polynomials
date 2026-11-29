import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Integral budgets for repeated degree halving

The loss at stage `s` is the positive integer `L / 2^s + 1`.
Its sum is linear in `L`, even when the number of stages grows like
`log L`. The integer grid grows at the reciprocal rate. These lemmas
are numerical ingredients of the scalar logarithm construction.
-/

namespace Laguerre.Slab
open Finset

def dyadicLoss (L s : ℕ) : ℕ := L/2^s+1

def dyadicStages (L : ℕ) : ℕ := Nat.log 2 (2*L)+1

def dyadicGrid (X s : ℕ) : ℕ := 2^s*X

theorem dyadicLoss_pos (L s : ℕ) : 1≤dyadicLoss L s := by
  exact Nat.succ_le_succ (Nat.zero_le _)

/-- Summing every dyadic quotient, for any finite truncation, costs at
most twice the original size. -/
theorem sum_dyadic_quotients_le (L K : ℕ) :
    (∑ s ∈ range K,L/2^s)≤2*L := by
  induction L using Nat.strong_induction_on generalizing K with
  | h L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    rcases K with _ | K
    · simp
    rw [Finset.sum_range_succ']
    simp only [pow_zero,Nat.div_one]
    have he : (∑ s ∈ range K,L/2^(s+1))=∑ s ∈ range K,(L/2)/2^s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_succ',Nat.div_div_eq_div_mul]
    rw [he]
    have hs := ih (L/2) (Nat.div_lt_self hL (by decide)) K
    have hdiv := Nat.div_mul_le_self L 2
    omega

theorem sum_dyadicLoss_le (L K : ℕ) :
    (∑ s ∈ range K,dyadicLoss L s)≤2*L+K := by
  simp only [dyadicLoss,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    smul_eq_mul,mul_one]
  exact Nat.add_le_add_right (sum_dyadic_quotients_le L K) K

theorem dyadicStages_pow_gt (L : ℕ) : 2*L<2^dyadicStages L :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem dyadicStages_eq {L : ℕ} (hL : 1≤L) :
    dyadicStages L=Nat.log 2 L+2 := by
  unfold dyadicStages
  rw [Nat.mul_comm 2 L,Nat.log_mul_base (by decide) (by omega)]

theorem dyadicStages_le {L : ℕ} (hL : 1≤L) : dyadicStages L≤3*L := by
  rw [dyadicStages_eq hL]
  have hl := Nat.log_le_self 2 L
  omega

theorem sum_dyadicLoss_stages_le {L : ℕ} (hL : 1≤L) :
    (∑ s ∈ range (dyadicStages L),dyadicLoss L s)≤5*L := by
  have hs := sum_dyadicLoss_le L (dyadicStages L)
  have hK := dyadicStages_le hL
  omega

theorem dyadic_power_le {L s : ℕ} (hL : 1≤L) (hs : s<dyadicStages L) :
    2^s≤2*L := by
  have hs' : s≤Nat.log 2 (2*L) := by dsimp [dyadicStages] at hs; omega
  exact (Nat.pow_le_pow_right (by decide) hs').trans
    (Nat.pow_log_le_self 2 (by omega))

theorem dyadicStages_power_le {L : ℕ} (hL : 1≤L) : 2^dyadicStages L≤4*L := by
  rw [dyadicStages_eq hL,pow_add]
  have hl := Nat.pow_log_le_self 2 (show L≠0 by omega)
  norm_num
  omega

/-- The product of grid size and derivative loss stays uniformly bounded
throughout the entire descent, including the last positive loss. -/
theorem dyadic_grid_loss_le {L s : ℕ} (hL : 1≤L) (hs : s<dyadicStages L) (X : ℕ) :
    dyadicGrid X s*dyadicLoss L s≤3*L*X := by
  have hp := dyadic_power_le hL hs
  have hd := Nat.div_mul_le_self L (2^s)
  have hcore : 2^s*dyadicLoss L s≤3*L := by
    unfold dyadicLoss
    nlinarith
  simpa only [dyadicGrid,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    Nat.mul_le_mul_right X hcore

theorem dyadic_loss_covers (L s : ℕ) : L≤2^s*dyadicLoss L s := by
  have hdiv := Nat.lt_mul_div_succ L (pow_pos (by decide : 0<2) s)
  exact hdiv.le

/-- Every coordinate initially bounded by `2*L` is zero after the
specified number of floor-halving operations. -/
theorem dyadic_coordinate_collapse (L d : ℕ) (hd : d≤2*L) :
    d/2^dyadicStages L=0 :=
  Nat.div_eq_of_lt (hd.trans_lt (dyadicStages_pow_gt L))

theorem dyadicStages_log_bound {L : ℕ} (hL : 1≤L) :
    (dyadicStages L : ℝ)≤2+Real.log (L : ℝ)/Real.log 2 := by
  rw [dyadicStages_eq hL]
  have hlog := Real.natLog_le_logb L 2
  simpa only [Nat.cast_add,Nat.cast_ofNat,Real.logb,add_comm] using
    add_le_add_right hlog 2

end Laguerre.Slab
