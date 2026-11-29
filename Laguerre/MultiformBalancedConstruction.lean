import Laguerre.MultiformParameterChoice

/-!
# A constructed proper character system in the balanced-height case

The rounded parameters are chosen from the input system. When every
height fits the resulting degree scale, all auxiliary-polynomial,
propagation, and zero-estimate budgets are proved. The output is an
actual primitive character matrix of smaller rank with controlled
weighted height product.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix Height
open scoped Classical

namespace RationalLogSystem

def numerators {r t : ℕ} (S : RationalLogSystem r t) (j : Fin r) : ℕ :=
  (S.bases j).num.natAbs

def denominators {r t : ℕ} (S : RationalLogSystem r t) (j : Fin r) : ℕ :=
  (S.bases j).den

theorem numerators_pos {r t : ℕ} (S : RationalLogSystem r t) (j : Fin r) :
    0 < S.numerators j := Int.natAbs_pos.mpr (Rat.num_pos.mpr (S.bases_pos j)).ne'

theorem denominators_pos {r t : ℕ} (S : RationalLogSystem r t) (j : Fin r) :
    0 < S.denominators j := (S.bases j).den_pos

theorem orbitLog_eq {r t : ℕ} (S : RationalLogSystem r t) :
    orbitLog S.numerators S.denominators = fun j => Real.log (S.bases j : ℝ) := by
  funext j
  have hn : (0 : ℝ) < (S.bases j).num := by
    exact_mod_cast Rat.num_pos.mpr (S.bases_pos j)
  have hd : (0 : ℝ) < (S.bases j).den := by exact_mod_cast (S.bases j).den_pos
  simp only [orbitLog,numerators,denominators,Rat.cast_def,
    Real.log_div hn.ne' hd.ne',Nat.cast_natAbs,Int.cast_abs,abs_of_pos hn]

theorem log_numerators_le {r t : ℕ} (S : RationalLogSystem r t) (j : Fin r) :
    Real.log (S.numerators j : ℝ) ≤ S.heights j :=
  (log_num_le_logHeight _).trans (S.height_bound j)

theorem log_denominators_le {r t : ℕ} (S : RationalLogSystem r t) (j : Fin r) :
    Real.log (S.denominators j : ℝ) ≤ S.heights j :=
  (log_den_le_logHeight _).trans (S.height_bound j)

end RationalLogSystem

def constructionScaleBound (r t : ℕ) : ℕ :=
  2*degreeScaleConstant r t*(logarithmFloor r t+2)

theorem constructionScaleBound_pos (r t : ℕ) : 1 ≤ constructionScaleBound r t := by
  have hV := degreeScaleConstant_pos r t
  unfold constructionScaleBound
  have hp : 0 < 2*degreeScaleConstant r t*(logarithmFloor r t+2) := by positivity
  omega

set_option maxHeartbeats 1600000 in
/-- For every input system choose actual integer parameters. Balanced
heights and sufficiently small forms then produce the smaller-rank
character system; the statement assumes no analytic lower-bound theorem. -/
theorem exists_balanced_character_parameters {r t : ℕ} (ht : 1 ≤ t) (htr : t ≤ r)
    (S : RationalLogSystem r t) :
    ∃ h H : ℕ, 1 ≤ h ∧ 1 ≤ H ∧ S.geometricHeight ≤ H ∧
      (h : ℝ) ≤ (constructionScaleBound r t : ℝ)*S.logParameter ∧
      (H : ℝ) ≤ (constructionScaleBound r t : ℝ)*S.geometricHeight*S.logParameter ∧
      Real.log (H : ℝ) ≤ (r+4 : ℝ)*h ∧
      Real.log ((t.factorial : ℝ)*S.coeffBound^t) ≤ (r+1 : ℝ)*h ∧
      S.logParameter ≤ (h : ℝ) ∧
      ((∀ j,S.heights j ≤ H) → ∀ δ : ℝ, 0 ≤ δ → (∀ i,|S.form i| ≤ δ) →
        δ ≤ Real.exp (-((constructionErrorConstant r t : ℝ)*S.geometricHeight*S.logParameter^3)) →
        ∃ (p : Fin t → Fin r) (c : Fin (r-t) → Fin r → ℤ)
            (ρ : ℕ) (M : Fin ρ → Fin r → ℤ),
          Function.Injective p ∧ (IntegerKernel.minor S.coeff p).det ≠ 0 ∧
          LinearIndependent ℚ (fun k i => (c k i : ℚ)) ∧
          (∀ k i, |(c k i : ℝ)| ≤ (t.factorial : ℝ)*S.coeffBound^t) ∧
          (∀ j : {j : Fin r // j ∉ Set.range p},
            (fun i => (IntegerKernel.direction S.coeff p j.val i : ℚ)) ∈
              Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ)))) ∧
          1 ≤ ρ ∧ ρ < r ∧ Work.BW.PrimSys M ∧
          1 ≤ ρ-(restriction c M).rank ∧ ρ-(restriction c M).rank ≤ t ∧
          (∏ j,weightedRowHeight S.heights (M j)) ≤
            shortBasisFactor r ρ*((r+1).factorial : ℝ)^2*h*
              (H : ℝ)^(ρ-(restriction c M).rank)) := by
  let K := multiplicityMultiplier r t
  let Lmul := centerMultiplier r t
  let V := degreeScaleConstant r t
  let U := upperScaleConstant r t
  let W : ℝ := (t.factorial : ℝ)*S.coeffBound^t
  have hK : 1 ≤ K := by dsimp [K,multiplicityMultiplier]; omega
  have hLmul : 1 ≤ Lmul := le_trans (by decide : 1 ≤ 2) (centerMultiplier_ge_two r t)
  have hV : (1 : ℝ) ≤ V := by exact_mod_cast degreeScaleConstant_pos r t
  have hU : (1 : ℝ) ≤ U := by exact_mod_cast upperScaleConstant_ge_one r t
  have hB : 1 ≤ S.coeffBound := by linarith [S.coeffBound_ge_four]
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos t) (one_le_pow₀ hB)
  have hA (j) : 1 ≤ S.heights j := by linarith [S.heights_ge_two j]
  have hApos (j) : 0 < S.heights j := by linarith [S.heights_ge_two j]
  obtain ⟨h,H,hh,hH,hKh,hhfloor,hTh,hhcap,hR,Hlo,Hhi,Hroot,hWlog,hHlog,hrlog,hLfactor⟩ :=
    exists_construction_scales ht htr S
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hR0 : 0 ≤ S.geometricHeight := by linarith [S.geometricHeight_ge_one]
  have hT0 : 0 ≤ S.logParameter := by linarith [S.logParameter_ge_one]
  have hcap0 : 0 ≤ (logarithmFloor r t+2 : ℝ) := by positivity
  have hhL : (h : ℝ) ≤ (constructionScaleBound r t : ℝ)*S.logParameter := by
    apply hhcap.trans
    have hm := mul_le_mul_of_nonneg_right
      (by nlinarith : (logarithmFloor r t+2 : ℝ) ≤
        2*(V : ℝ)*(logarithmFloor r t+2)) hT0
    simpa only [constructionScaleBound,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,V] using hm
  have hHL : (H : ℝ) ≤ (constructionScaleBound r t : ℝ)*S.geometricHeight*S.logParameter := by
    have hm := mul_le_mul_of_nonneg_left hhcap
      (show 0 ≤ 2*(V : ℝ)*S.geometricHeight by positivity)
    apply Hroot.trans
    simpa only [constructionScaleBound,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,V,
      mul_assoc,mul_comm,mul_left_comm] using hm
  refine ⟨h,H,hh,hH,hR,hhL,hHL,hHlog,hWlog,hTh,?_⟩
  intro hAH δ hδ hsmall hδtiny
  let D := parameterDegrees S.heights H h
  let Mlog := parameterMassExponent S.heights H h W (r-t) K
  let Sstep := Lmul*h^2
  let Tstep := K*H
  let T := (r+1)*K*H
  let T0 := 2*(r+1)*K*H
  let L : ℝ := ((r+1)*Lmul*h^2 : ℕ)
  have hD : ∀ i,1 ≤ D i := parameterDegrees_pos S.heights H h hApos hAH hH hh
  have hDA (i) : (D i.succ : ℝ)*S.heights i ≤ H :=
    parameterDegrees_weighted_le S.heights H h hApos i
  have hcount : 2*((2*h^2+1)*(T0+1)^(r-t+1)) ≤ ∏ i,(D i+1) := by
    apply parameterDegrees_dimension_count (t:=t) (q:=r-t) (by omega) hH hh hK
      S.heights hApos
    convert Hlo using 1
    dsimp [degreeScaleConstant,dimensionConstant,K,RationalLogSystem.heightProduct]
    push_cast
    rw [mul_pow]
    ring
  have hbudget : T+(r+1)*Tstep ≤ T0 := by dsimp [T,Tstep,T0]; nlinarith
  have hS : 1 ≤ h^2 := one_le_pow₀ hh
  have hSL : ((h^2 : ℕ) : ℝ)+1 ≤ ((r+1)*Sstep : ℕ) := by
    simpa only [Sstep,Nat.mul_assoc] using
      parameter_radius_covers_initial_grid (show 1≤r by omega) hh hLmul
  have hMass : Mlog ≤ (parameterMassConstant r : ℝ)*H*(h : ℝ)^2 :=
    parameter_mass_exponent_bound S.heights W (Nat.sub_le r t) hA hH hh hKh hW hWlog hHlog hrlog
  have hClog := parameter_derivative_log_bound S.heights H h W hA hH hh hW hWlog hHlog hrlog
  have hLlog := parameter_radius_log_bound hLmul hh hLfactor
  have houter := parameter_outer_inequality S.heights W Mlog hA hH hh hKh hMass hClog hLlog
    (show parameterGrowthConstant r Lmul+parameterArithmeticConstant r Lmul+3 < (r+1)*K by
      have hm : K ≤ (r+1)*K := Nat.le_mul_of_pos_left K (by omega)
      dsimp [K,multiplicityMultiplier,Lmul] at hm ⊢
      omega)
  have hcost := parameter_error_cost_le_height_root (t:=t) S.heights W Mlog V S.heightProduct
    hA hH hh hLmul hKh hMass hClog hLlog Hroot
  have hth : t ≤ h := by
    have hf : logarithmFloor r t ≤ h := by exact_mod_cast hhfloor
    have hrh := (logarithmFloor_bounds r t).2.1.trans hf
    omega
  have hmult := projection_multiplier_bound ht hth (lt_of_lt_of_le zero_lt_one hW) hWlog
  have herror : (t : ℝ)*W*δ ≤ Real.exp (-propagationErrorCost D S.heights W Mlog L
      (h^2) T T) := by
    apply exponential_projection_budget
      (c := (logarithmFloor r t : ℝ)+2)
      (E := 2*(parameterErrorConstant r K Lmul : ℝ)*V)
      (g := (r : ℝ)+2)
      S.geometricHeight_ge_one S.logParameter_ge_one
      (Nat.cast_nonneg h)
      (by linarith [Nat.cast_nonneg (α:=ℝ) (logarithmFloor r t)])
      (by positivity) (by positivity) hhcap hmult hδ
    · convert hδtiny using 1
      dsimp [constructionErrorConstant,K,Lmul,V]
      push_cast
      ring
    · exact hcost
  have hsep := parameter_zero_separation (t:=t) (q:=r-t) (by omega) hH hK hKh hU
    S.heightProduct_pos Hhi (centerMultiplier_strict r t)
  have hlogs : LinearIndependent ℚ (orbitLog S.numerators S.denominators) := by
    rw [S.orbitLog_eq]
    exact S.logs_independent
  have hforms : ∀ i,|∑ j,(S.coeff i j : ℝ)*orbitLog S.numerators S.denominators j| ≤ δ := by
    rw [S.orbitLog_eq]
    exact hsmall
  have hMlogeq : auxiliaryMassExponent D S.heights W (r-t+1) (h^2) T0 = Mlog := rfl
  have herror' : (t : ℝ)*(t.factorial : ℝ)*S.coeffBound^t*δ ≤
      Real.exp (-propagationErrorCost D S.heights W
        (auxiliaryMassExponent D S.heights W (r-t+1) (h^2) T0)
        (((r+1)*Sstep : ℕ) : ℝ) (h^2) ((r+1)*Tstep) T) := by
    simpa only [hMlogeq,W,Sstep,Tstep,T,L,Nat.mul_assoc,mul_assoc] using herror
  obtain ⟨p,c,ε,ρ,M,hp,hdet,hc,hcB,hspan,hρ,hρr,hM,hdpos,hdle,hbound⟩ :=
    exists_proper_character_basis_of_small_forms S.coeff S.rows_independent hB hδ S.coeff_bound
      S.numerators S.denominators S.numerators_pos S.denominators_pos hlogs S.heights hA
      S.log_numerators_le S.log_denominators_le hforms D hD (H : ℝ) hDA
      (h^2) T0 Sstep Tstep T hS hcount hbudget hSL herror'
      (by
        change propagationGrowthExponent D S.heights W Mlog (((r+1)*Sstep : ℕ) : ℝ)
          ((r+1)*Tstep) + propagationArithmeticExponent D S.heights (((r+1)*Sstep : ℕ) : ℝ)
          +3*Real.log 2 < (T+1 : ℝ)*(2*(h^2 : ℕ)+1)*Real.log 2
        simpa only [Sstep,Tstep,T,K,Nat.mul_assoc,Nat.cast_add,Nat.cast_one] using houter)
      hsep.1 (by simpa only [D,parameterDegrees_zero] using hsep.2.1)
      hsep.2.2.1 (by simpa only [D,parameterDegrees_zero,Tstep,Sstep,Lmul,
        RationalLogSystem.heightProduct] using hsep.2.2.2)
  have hell := (restriction_rank_defect c hc M hM.1).1
  have hZ : 0 ≤ ∏ j,weightedRowHeight S.heights (M j) :=
    Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hApos i).le (abs_nonneg _)))
  have hHT : (H : ℝ) ≤ Tstep := by
    dsimp [Tstep]
    exact_mod_cast Nat.le_mul_of_pos_left H (show 0<K by omega)
  have hcoarse := short_basis_product_le_coarse c M hρr.le hell ε hHr hhr
    (by simp [D,parameterDegrees_zero,Nat.cast_mul] : (D 0 : ℝ) ≤ (H : ℝ)*h)
    hZ Sstep Tstep hHT hbound
  exact ⟨p,c,ρ,M,hp,hdet,hc,hcB,hspan,hρ,hρr,hM,hdpos,hdle,hcoarse⟩

end Laguerre.Multiform
