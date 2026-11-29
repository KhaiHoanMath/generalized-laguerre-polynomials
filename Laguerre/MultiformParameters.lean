import Laguerre.MultiformAuxiliaryRows
import Laguerre.MultiformProperRank

/-!
# Degree and multiplicity parameters for the multiform construction

These elementary bounds implement the degree choice used by the
auxiliary polynomial and the subgroup zero estimate. All rounding,
monomial counts, and binomial multiplicity factors are retained.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset
open scoped Classical

/-- The additive degree is `Hh`; each torus degree is the integer part
of the common height budget divided by its individual height. -/
def parameterDegrees {r : ℕ} (A : Fin r → ℝ) (H h : ℕ) : Fin (r+1) → ℕ :=
  Fin.cons (H*h) (fun i => ⌊(H : ℝ)/A i⌋₊)

@[simp] theorem parameterDegrees_zero {r : ℕ} (A : Fin r → ℝ) (H h : ℕ) :
    parameterDegrees A H h 0 = H*h := rfl

@[simp] theorem parameterDegrees_succ {r : ℕ} (A : Fin r → ℝ) (H h : ℕ) (i : Fin r) :
    parameterDegrees A H h i.succ = ⌊(H : ℝ)/A i⌋₊ := rfl

theorem parameterDegrees_pos {r : ℕ} (A : Fin r → ℝ) (H h : ℕ)
    (hA : ∀ i, 0 < A i) (hAH : ∀ i, A i ≤ H) (hH : 1 ≤ H) (hh : 1 ≤ h) :
    ∀ i, 1 ≤ parameterDegrees A H h i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [parameterDegrees_zero]
    exact Nat.mul_pos (by omega) (by omega)
  · rw [parameterDegrees_succ,Nat.one_le_floor_iff]
    exact (one_le_div (hA j)).mpr (hAH j)

theorem parameterDegrees_weighted_le {r : ℕ} (A : Fin r → ℝ) (H h : ℕ)
    (hA : ∀ i, 0 < A i) (i : Fin r) :
    (parameterDegrees A H h i.succ : ℝ)*A i ≤ H := by
  rw [parameterDegrees_succ]
  have hf := Nat.floor_le (div_nonneg (Nat.cast_nonneg H) (hA i).le)
  exact (mul_le_mul_of_nonneg_right hf (hA i).le).trans_eq
    (div_mul_cancel₀ _ (hA i).ne')

theorem parameterDegrees_card_lower {r : ℕ} (A : Fin r → ℝ) (H h : ℕ)
    (hA : ∀ i, 0 < A i) :
    (H : ℝ)^(r+1)*h ≤ (∏ i,A i)*
      (∏ i,(parameterDegrees A H h i+1 : ℕ) : ℕ) := by
  have htorus : (H : ℝ)^r ≤
      (∏ i,A i)*(∏ i : Fin r,(((⌊(H : ℝ)/A i⌋₊ : ℕ) : ℝ)+1)) := by
    calc
      _ = ∏ _i : Fin r,(H : ℝ) := by simp
      _ ≤ ∏ i : Fin r,A i*((⌊(H : ℝ)/A i⌋₊ : ℕ)+1) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg H)
        intro i _
        have hf := (Nat.lt_floor_add_one ((H : ℝ)/A i)).le
        have hm := mul_le_mul_of_nonneg_left hf (hA i).le
        simpa only [mul_div_cancel₀ _ (hA i).ne'] using hm
      _ = _ := Finset.prod_mul_distrib
  have hΩ : 0 ≤ ∏ i,A i := Finset.prod_nonneg (fun i _ => (hA i).le)
  have hP : 0 ≤ ∏ i : Fin r,(((⌊(H : ℝ)/A i⌋₊ : ℕ) : ℝ)+1) := by positivity
  have hm := mul_le_mul_of_nonneg_left htorus (by positivity : 0 ≤ (H : ℝ)*h)
  have hmore := mul_le_mul_of_nonneg_right
    (by linarith : (H : ℝ)*h ≤ (H : ℝ)*h+1) (mul_nonneg hΩ hP)
  have hfull := hm.trans hmore
  rw [Nat.cast_prod,Fin.prod_univ_succ]
  simp only [parameterDegrees_zero,parameterDegrees_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  convert hfull using 1 <;> first | rfl | ring

/-- The rounded degree box contains twice as many monomials as the
signed grid of mixed derivative equations. -/
theorem parameterDegrees_dimension_count {r t q H h K : ℕ}
    (hr : r = t+q) (hH : 1 ≤ H) (hh : 1 ≤ h) (hK : 1 ≤ K)
    (A : Fin r → ℝ) (hA : ∀ i, 0 < A i)
    (hscale : 6*((((2*r+3)*K : ℕ) : ℝ)^(q+1))*(∏ i,A i)*h ≤ (H : ℝ)^t) :
    2*((2*h^2+1)*(2*(r+1)*K*H+1)^(q+1)) ≤
      ∏ i,(parameterDegrees A H h i+1) := by
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hΩ : 0 < ∏ i,A i := Finset.prod_pos (fun i _ => hA i)
  have htime : ((2*(r+1)*K*H+1 : ℕ) : ℝ) ≤ (((2*r+3)*K : ℕ) : ℝ)*H := by
    push_cast
    have hkH : (1 : ℝ) ≤ (K : ℝ)*H := one_le_mul_of_one_le_of_one_le hKr hHr
    nlinarith only [hkH]
  have hcenters : ((2*(2*h^2+1) : ℕ) : ℝ) ≤ 6*(h : ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg ((h : ℝ)-1)]
  have hcount : ((2*((2*h^2+1)*(2*(r+1)*K*H+1)^(q+1)) : ℕ) : ℝ) ≤
      6*(h : ℝ)^2*((((2*r+3)*K : ℕ) : ℝ)*H)^(q+1) := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (2*(r+1)*K*H+1)) htime (q+1)
    have hm := mul_le_mul hcenters hp (by positivity) (by positivity)
    push_cast at hm ⊢
    nlinarith only [hm]
  have hscaled := mul_le_mul_of_nonneg_right hscale
    (by positivity : 0 ≤ (H : ℝ)^(q+1)*h)
  have hbudget : (∏ i,A i)*(6*(h : ℝ)^2*((((2*r+3)*K : ℕ) : ℝ)*H)^(q+1)) ≤
      (H : ℝ)^(r+1)*h := by
    rw [show r+1=t+(q+1) by omega,pow_add,mul_pow]
    convert hscaled using 1 <;> first | rfl | ring
  have htotal := (mul_le_mul_of_nonneg_left hcount hΩ.le).trans
    (hbudget.trans (parameterDegrees_card_lower A H h hA))
  exact_mod_cast (le_of_mul_le_mul_left htotal hΩ)

/-- A binomial multiplicity is bounded below by a pure power divided
by the factorial. The weaker numerator `T^k` simplifies all later uses. -/
theorem binomial_power_lower (T k : ℕ) :
    (T : ℝ)^k ≤ (k.factorial : ℝ)*((T+k).choose k : ℝ) := by
  have hh := Nat.pow_succ_le_ascFactorial (T+1) k
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at hh
  have hp : T^k ≤ (T+1)^k := Nat.pow_le_pow_left (Nat.le_succ T) k
  exact_mod_cast hp.trans hh

theorem lt_choose_mul_of_factorial_mul_lt (T k S : ℕ) {L Ω : ℝ}
    (hΩ : 0 ≤ Ω)
    (h : L*(k.factorial : ℝ) < (T : ℝ)^k*S*Ω) :
    L < ((T+k).choose k : ℝ)*(S+1)*Ω := by
  have hp := mul_le_mul_of_nonneg_right (binomial_power_lower T k)
    (by positivity : 0 ≤ (S : ℝ)*Ω)
  have hs : (S : ℝ) ≤ S+1 := by linarith
  have hm := mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (k.factorial : ℝ)*((T+k).choose k : ℝ)*Ω)
  apply lt_of_mul_lt_mul_right (a := (k.factorial : ℝ))
  · nlinarith only [h,hp,hm]
  · positivity

/-- The large center budget excludes all zero-defect subgroups. This
single inequality covers both values of the additive-coordinate flag. -/
theorem parameter_local_separation {r H h K Lmul : ℕ}
    (hH : 1 ≤ H) (hh : 1 ≤ h) (hK : 1 ≤ K)
    (hLmul : ((r+1).factorial : ℝ)^2 < Lmul) :
    ∀ k, k ≤ r+1 →
      ((r+1).factorial : ℝ)*h*(H : ℝ)^k <
        (((K*H+k).choose k : ℕ) : ℝ)*((Lmul*h^2 : ℕ)+1) := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hF : 0 < ((r+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r+1)
  have hLmul0 : (0 : ℝ) < Lmul := (sq_pos_of_pos hF).trans hLmul
  have hS : ((r+1).factorial : ℝ)^2*h < ((Lmul*h^2 : ℕ) : ℝ) := by
    push_cast
    have hh0 : (0 : ℝ) < h := by linarith
    calc
      _ < (Lmul : ℝ)*h := mul_lt_mul_of_pos_right hLmul hh0
      _ ≤ (Lmul : ℝ)*h^2 := mul_le_mul_of_nonneg_left
        (by nlinarith : (h : ℝ) ≤ (h : ℝ)^2) hLmul0.le
  intro k hk
  have hkF : (k.factorial : ℝ) ≤ (r+1).factorial := by
    exact_mod_cast Nat.factorial_le hk
  have hpow : (H : ℝ)^k ≤ ((K*H : ℕ) : ℝ)^k := by
    apply pow_le_pow_left₀ hHr.le
    simpa only [Nat.cast_mul] using le_mul_of_one_le_left hHr.le hKr
  have hhyp : (((r+1).factorial : ℝ)*h*(H : ℝ)^k)*(k.factorial : ℝ) <
      ((K*H : ℕ) : ℝ)^k*((Lmul*h^2 : ℕ) : ℝ)*1 := by
    have hleft := mul_le_mul_of_nonneg_left hkF
      (by positivity : 0 ≤ ((r+1).factorial : ℝ)*h*(H : ℝ)^k)
    have hstrict := mul_lt_mul_of_pos_right hS (pow_pos hHr k)
    have hright := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (Lmul*h^2))
    nlinarith only [hleft,hstrict,hright]
  simpa only [mul_one] using
    lt_choose_mul_of_factorial_mul_lt (K*H) k (Lmul*h^2) (by norm_num : (0 : ℝ) ≤ 1) hhyp

/-- Full-rank subgroups are excluded by the upper height-scale budget
and two scalar inequalities on the center and logarithm parameters. -/
theorem parameter_full_rank_separation {r t q H h K Lmul : ℕ}
    (hr : r = t+q) (hH : 1 ≤ H) (hh : 1 ≤ h) (hK : 1 ≤ K)
    {U Ω : ℝ} (_hU : 0 < U) (hΩ : 0 < Ω)
    (hscale : (H : ℝ)^t ≤ U*(K : ℝ)^(q+1)*Ω*h)
    (hLmul : U*((r+1).factorial : ℝ)^2 < Lmul)
    (hlog : U*((r+1).factorial : ℝ)^2*K < (Lmul : ℝ)*h) :
    ((r+1).factorial : ℝ)*(H : ℝ)^r <
      (((K*H+q).choose q : ℕ) : ℝ)*((Lmul*h^2 : ℕ)+1)*Ω ∧
    ((r+1).factorial : ℝ)*((H*h : ℕ) : ℝ)*(H : ℝ)^r <
      (((K*H+(q+1)).choose (q+1) : ℕ) : ℝ)*((Lmul*h^2 : ℕ)+1)*Ω := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hhr : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hF : 0 < ((r+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r+1)
  have hqF : (q.factorial : ℝ) ≤ (r+1).factorial := by
    exact_mod_cast Nat.factorial_le (show q ≤ r+1 by omega)
  have hqF' : ((q+1).factorial : ℝ) ≤ (r+1).factorial := by
    exact_mod_cast Nat.factorial_le (show q+1 ≤ r+1 by omega)
  constructor
  · apply lt_choose_mul_of_factorial_mul_lt (K*H) q (Lmul*h^2) hΩ.le
    have hfirst := mul_le_mul_of_nonneg_left hqF
      (by positivity : 0 ≤ ((r+1).factorial : ℝ)*(H : ℝ)^r)
    have hmiddle := mul_le_mul_of_nonneg_left hscale
      (by positivity : 0 ≤ ((r+1).factorial : ℝ)^2*(H : ℝ)^q)
    have hlast := mul_lt_mul_of_pos_right hlog
      (show 0 < (K : ℝ)^q*Ω*h*(H : ℝ)^q by positivity)
    have hp : (H : ℝ)^r = (H : ℝ)^t*(H : ℝ)^q := by
      rw [show r=t+q from hr,pow_add]
    rw [hp] at hfirst ⊢
    rw [show (K : ℝ)^(q+1)=(K : ℝ)^q*K from pow_succ _ _] at hmiddle
    push_cast
    rw [mul_pow]
    nlinarith only [hfirst,hmiddle,hlast]
  · apply lt_choose_mul_of_factorial_mul_lt (K*H) (q+1) (Lmul*h^2) hΩ.le
    have hfirst := mul_le_mul_of_nonneg_left hqF'
      (by positivity : 0 ≤ ((r+1).factorial : ℝ)*(H : ℝ)^(r+1)*h)
    have hmiddle := mul_le_mul_of_nonneg_left hscale
      (by positivity : 0 ≤ ((r+1).factorial : ℝ)^2*(H : ℝ)^(q+1)*h)
    have hlast := mul_lt_mul_of_pos_right hLmul
      (show 0 < (K : ℝ)^(q+1)*Ω*(h : ℝ)^2*(H : ℝ)^(q+1) by positivity)
    have hp : (H : ℝ)^(r+1) = (H : ℝ)^t*(H : ℝ)^(q+1) := by
      rw [show r+1=t+(q+1) by omega,pow_add]
    rw [hp] at hfirst
    have hp' : (H : ℝ)*(H : ℝ)^r = (H : ℝ)^t*(H : ℝ)^(q+1) := by
      rw [←hp,pow_succ]; ring
    have hid : ((r+1).factorial : ℝ)*((H*h : ℕ) : ℝ)*(H : ℝ)^r =
        ((r+1).factorial : ℝ)*(H : ℝ)^t*(H : ℝ)^(q+1)*h := by
      push_cast
      calc
        _ = ((r+1).factorial : ℝ)*((H : ℝ)*(H : ℝ)^r)*h := by ring
        _ = _ := by rw [hp']; ring
    rw [hid]
    push_cast
    rw [mul_pow]
    nlinarith only [hfirst,hmiddle,hlast]

/-- All four numerical premises of the proper-subgroup zero estimate
follow from the same scale bounds. The center multiplier is independent
of `K`; choosing the logarithm parameter at least `K` handles the true flag. -/
theorem parameter_zero_separation {r t q H h K Lmul : ℕ}
    (hr : r = t+q) (hH : 1 ≤ H) (hK : 1 ≤ K) (hKh : K ≤ h)
    {U Ω : ℝ} (hU : 1 ≤ U) (hΩ : 0 < Ω)
    (hscale : (H : ℝ)^t ≤ U*(K : ℝ)^(q+1)*Ω*h)
    (hLmul : U*((r+1).factorial : ℝ)^2 < Lmul) :
    (∀ k, k ≤ r → ((r+1).factorial : ℝ)*(H : ℝ)^k <
      (((K*H+k).choose k : ℕ) : ℝ)*((Lmul*h^2 : ℕ)+1)) ∧
    (∀ k, k ≤ r → ((r+1).factorial : ℝ)*((H*h : ℕ) : ℝ)*(H : ℝ)^k <
      (((K*H+(k+1)).choose (k+1) : ℕ) : ℝ)*((Lmul*h^2 : ℕ)+1)) ∧
    ((r+1).factorial : ℝ)*(H : ℝ)^r <
      (((K*H+q).choose q : ℕ) : ℝ)*((Lmul*h^2 : ℕ)+1)*Ω ∧
    ((r+1).factorial : ℝ)*((H*h : ℕ) : ℝ)*(H : ℝ)^r <
      (((K*H+(q+1)).choose (q+1) : ℕ) : ℝ)*((Lmul*h^2 : ℕ)+1)*Ω := by
  have hh : 1 ≤ h := hK.trans hKh
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hF : 0 < ((r+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r+1)
  have hFcenter : ((r+1).factorial : ℝ)^2 < Lmul :=
    (le_mul_of_one_le_left (sq_nonneg _) hU).trans_lt hLmul
  have hloc := parameter_local_separation hH hh hK hFcenter
  have hlog : U*((r+1).factorial : ℝ)^2*K < (Lmul : ℝ)*h := by
    calc
      _ < (Lmul : ℝ)*K := mul_lt_mul_of_pos_right hLmul
        (by exact_mod_cast (show 0 < K by omega))
      _ ≤ (Lmul : ℝ)*h := mul_le_mul_of_nonneg_left (by exact_mod_cast hKh) (Nat.cast_nonneg _)
  have hfull := parameter_full_rank_separation hr hH hh hK (by linarith) hΩ hscale hLmul hlog
  refine ⟨?_,?_,hfull⟩
  · intro k hk
    have hm := mul_le_mul_of_nonneg_left hhr
      (show 0 ≤ ((r+1).factorial : ℝ)*(H : ℝ)^k by positivity)
    have hh' := hloc k (by omega)
    nlinarith only [hm,hh']
  · intro k hk
    have hh' := hloc (k+1) (by omega)
    rw [pow_succ] at hh'
    push_cast at hh' ⊢
    nlinarith only [hh']

/-- Integer rounding of the logarithm parameter costs only a fixed
multiple of its unrounded value. -/
theorem exists_logarithm_parameter {h₀ T : ℝ} (hh₀ : 0 ≤ h₀) (hT : 1 ≤ T) :
    ∃ h : ℕ, 1 ≤ h ∧ h₀ ≤ h ∧ T ≤ h ∧ (h : ℝ) ≤ (h₀+2)*T := by
  let h : ℕ := ⌈max h₀ T⌉₊
  have hbase : max h₀ T ≤ (h : ℝ) := Nat.le_ceil _
  have hpos : 1 ≤ h := by
    exact_mod_cast hT.trans ((le_max_right _ _).trans hbase)
  refine ⟨h,hpos,(le_max_left _ _).trans hbase,(le_max_right _ _).trans hbase,?_⟩
  have hround : (h : ℝ) < max h₀ T+1 := Nat.ceil_lt_add_one (le_max_of_le_left hh₀)
  have hmax : max h₀ T ≤ (h₀+1)*T := by
    apply max_le
    · nlinarith only [mul_le_mul_of_nonneg_left hT hh₀,hT]
    · nlinarith only [mul_nonneg hh₀ (by linarith : 0 ≤ T)]
  linarith

/-- Ceiling the positive height-product scale preserves both the lower
dimension budget and the upper zero-estimate budget. -/
theorem exists_height_parameter {t : ℕ} (ht : 1 ≤ t)
    {V Ω h : ℝ} (hV : 1 ≤ V) (hΩ : 1 ≤ Ω) (hh : 1 ≤ h) :
    ∃ H : ℕ, 1 ≤ H ∧ V*Ω*h ≤ (H : ℝ)^t ∧
      (H : ℝ)^t ≤ (2 : ℝ)^t*V*Ω*h ∧
      (H : ℝ) ≤ 2*V*Ω^(1/(t : ℝ))*h := by
  let x : ℝ := (V*Ω*h)^(1/(t : ℝ))
  have hbase : 1 ≤ V*Ω*h := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hV hΩ) hh
  have hx : 1 ≤ x := Real.one_le_rpow hbase (by positivity)
  have hx0 : 0 ≤ x := by linarith
  have hxpow : x^t = V*Ω*h := by
    simpa only [x,one_div] using
      Real.rpow_inv_natCast_pow (by linarith : 0 ≤ V*Ω*h) (by omega : t ≠ 0)
  let H : ℕ := ⌈x⌉₊
  have hxH : x ≤ H := Nat.le_ceil _
  have hH1 : 1 ≤ H := by exact_mod_cast hx.trans hxH
  have hH2 : (H : ℝ) ≤ 2*x := by
    have hc : (H : ℝ) < x+1 := Nat.ceil_lt_add_one hx0
    linarith
  have hlo := pow_le_pow_left₀ hx0 hxH t
  rw [hxpow] at hlo
  have hhi := pow_le_pow_left₀ (Nat.cast_nonneg H) hH2 t
  rw [mul_pow,hxpow] at hhi
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hinv : (1/(t : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr htR
  have hVpow := Real.rpow_le_self_of_one_le hV hinv
  have hhpow := Real.rpow_le_self_of_one_le hh hinv
  have hxbound : x ≤ V*Ω^(1/(t : ℝ))*h := by
    dsimp [x]
    rw [Real.mul_rpow (by positivity) (by linarith),Real.mul_rpow (by linarith) (by linarith)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hVpow (by positivity)) hhpow
      (by positivity) (by positivity)
  refine ⟨H,hH1,hlo,?_,?_⟩
  · nlinarith only [hhi]
  · calc
      _ ≤ 2*x := hH2
      _ ≤ 2*(V*Ω^(1/(t : ℝ))*h) :=
        mul_le_mul_of_nonneg_left hxbound (by norm_num)
      _ = _ := by ring

end Laguerre.Multiform
