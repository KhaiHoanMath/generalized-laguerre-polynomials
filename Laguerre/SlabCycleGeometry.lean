import Laguerre.SlabDyadicParameters
import Laguerre.SlabStageBounds
import Mathlib.Tactic

/-!
# Grid geometry within one complete scalar descent cycle

The odd grid is followed by successive doubled integer grids. The final
integer grid has enough nodes to pay for the degree of the multiquadratic
field in the half-step. Every interpolation loss is the same dyadic loss.
-/

noncomputable section
namespace Laguerre.Slab

def cycleRadius (X s ν : ℕ) : ℕ := 2^(ν+1)*dyadicGrid X s

theorem cycleRadius_zero (X s : ℕ) : cycleRadius X s 0=2*dyadicGrid X s := by
  simp [cycleRadius]

theorem cycleRadius_succ (X s ν : ℕ) :
    cycleRadius X s (ν+1)=2*cycleRadius X s ν := by
  simp only [cycleRadius,pow_succ]
  ring

theorem dyadicGrid_pos {X : ℕ} (hX : 1≤X) (s : ℕ) : 1≤dyadicGrid X s := by
  have hp : 1≤(2:ℕ)^s := Nat.one_le_pow _ _ (by norm_num)
  simpa only [dyadicGrid,Nat.one_mul] using Nat.mul_le_mul hp hX

theorem dyadicGrid_le_cycleRadius (X s ν : ℕ) :
    dyadicGrid X s≤cycleRadius X s ν := by
  have hp : 1≤(2:ℕ)^(ν+1) := Nat.one_le_pow _ _ (by norm_num)
  simpa only [cycleRadius,Nat.one_mul] using Nat.mul_le_mul_right (dyadicGrid X s) hp

theorem dyadicGrid_succ (X s : ℕ) : dyadicGrid X (s+1)=2*dyadicGrid X s := by
  simp only [dyadicGrid,pow_succ]
  ring

theorem dyadic_grid_width_product (L X s : ℕ) :
    ((L:ℝ)/(2:ℝ)^s)*(dyadicGrid X s:ℝ)=(L:ℝ)*X := by
  have h2 : (2:ℝ)^s≠0 := by positivity
  simp only [dyadicGrid,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem cycle_width_product (L X s ν : ℕ) :
    ((L:ℝ)/(2:ℝ)^s)*(cycleRadius X s ν:ℝ)=
      (2:ℝ)^(ν+1)*((L:ℝ)*X) := by
  simp only [cycleRadius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_left_comm,dyadic_grid_width_product]

theorem cycleRadius_ge_two {X : ℕ} (hX : 1≤X) (s ν : ℕ) :
    2≤cycleRadius X s ν := by
  have hp : 1≤(2:ℕ)^ν := Nat.one_le_pow _ _ (by norm_num)
  have hs : 1≤(2:ℕ)^s := Nat.one_le_pow _ _ (by norm_num)
  have hgrid : 1≤(2:ℕ)^s*X := by
    simpa using Nat.mul_le_mul hs hX
  have hpow : 2≤(2:ℕ)^(ν+1) := by rw [pow_succ]; omega
  simpa only [cycleRadius,dyadicGrid,Nat.mul_one] using Nat.mul_le_mul hpow hgrid

/-- Every grid used before the half-step lies in the numerical range
of the scalar interpolation gate. -/
theorem cycle_scale_bounds {r L X s ν : ℕ}
    (hr : 2≤r) (hL : 1≤L) (hX : 1≤X)
    (hs : s<dyadicStages L) (hν : ν≤r+1) :
    1≤(L:ℝ)*X ∧ 2≤(cycleRadius X s ν:ℝ) ∧
    1≤(dyadicLoss L s:ℝ) ∧
    0≤(L:ℝ)/(2:ℝ)^s ∧
    (L:ℝ)/(2:ℝ)^s≤(dyadicLoss L s:ℝ) ∧
    2*((L:ℝ)*X)≤((L:ℝ)/(2:ℝ)^s)*(cycleRadius X s ν:ℝ) ∧
    (dyadicLoss L s:ℝ)*(cycleRadius X s ν:ℝ)≤12*(2:ℝ)^r*((L:ℝ)*X) ∧
    (cycleRadius X s ν:ℝ)≤8*(2:ℝ)^r*((L:ℝ)*X) := by
  have hLr : (1:ℝ)≤L := by exact_mod_cast hL
  have hXr : (1:ℝ)≤X := by exact_mod_cast hX
  have hP : 1≤(L:ℝ)*X := by
    simpa using mul_le_mul hLr hXr zero_le_one (by linarith : (0:ℝ)≤L)
  have hq : (1:ℝ)≤dyadicLoss L s := by exact_mod_cast dyadicLoss_pos L s
  have h2pos : (0:ℝ)<2^s := by positivity
  have hqbound : (L:ℝ)/(2:ℝ)^s≤(dyadicLoss L s:ℝ) := by
    apply (div_le_iff₀ h2pos).mpr
    have h := dyadic_loss_covers L s
    exact_mod_cast (by simpa only [Nat.mul_comm] using h)
  have hpowlo : (2:ℝ)≤2^(ν+1) := by
    have hh : (1:ℝ)≤2^ν := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith
  have hpowhi : (2:ℝ)^(ν+1)≤4*(2:ℝ)^r := by
    have hh := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num)
      (show ν+1≤r+2 by omega)
    apply hh.trans_eq
    rw [pow_add]
    norm_num
    ring
  have hqgrid : (dyadicLoss L s:ℝ)*(dyadicGrid X s:ℝ)≤3*((L:ℝ)*X) := by
    have hh := dyadic_grid_loss_le hL hs X
    exact_mod_cast (by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh)
  have hgrid : (dyadicGrid X s:ℝ)≤2*((L:ℝ)*X) := by
    have hh := Nat.mul_le_mul_right X (dyadic_power_le hL hs)
    exact_mod_cast (by simpa only [dyadicGrid,Nat.mul_assoc] using hh)
  refine ⟨hP,?_,hq,by positivity,hqbound,?_,?_,?_⟩
  · exact_mod_cast cycleRadius_ge_two hX s ν
  · rw [cycle_width_product]
    exact mul_le_mul_of_nonneg_right hpowlo (by positivity)
  · simp only [cycleRadius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hh := mul_le_mul hpowhi hqgrid (by positivity)
      (by positivity : 0≤4*(2:ℝ)^r)
    nlinarith only [hh]
  · simp only [cycleRadius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hh := mul_le_mul hpowhi hgrid (by positivity)
      (by positivity : 0≤4*(2:ℝ)^r)
    nlinarith only [hh]

theorem dyadic_loss_log_bound {L X s : ℕ} (hL : 1≤L)
    {A : ℝ} (hA : 1≤A) (hlogA : Real.log A≤X) :
    (dyadicLoss L s:ℝ)*Real.log A≤2*((L:ℝ)*X) := by
  have hq : dyadicLoss L s≤2*L := by
    dsimp [dyadicLoss]
    have hh := Nat.div_le_self L (2^s)
    omega
  have hqr : (dyadicLoss L s:ℝ)≤2*(L:ℝ) := by exact_mod_cast hq
  have hh := mul_le_mul hqr hlogA (Real.log_nonneg hA) (by positivity)
  nlinarith only [hh]

end Laguerre.Slab
