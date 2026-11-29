import Laguerre.EffectivePrimeHeights
import Laguerre.LogarithmicFormsFibers
import Laguerre.ScalarNaturalCoefficient
import Laguerre.UniformIrreducibility

/-! Closed natural cutoffs for the scalar large-parameter argument. -/

namespace Laguerre.EffectiveCutoff
open Real Polynomial UniqueFactorizationMonoid

/-- A direct explicit threshold for a reciprocal natural real power. -/
theorem constant_lt_rpow_of_power_threshold {M d n : ℕ}
    (hd : 0<d) (hn : (M+1)^d≤n) : (M : ℝ)<(n : ℝ)^(1/(d : ℝ)) := by
  have hb : (0 : ℝ)≤((M+1 : ℕ) : ℝ) := by positivity
  have hn' : (((M+1 : ℕ) : ℝ)^d)≤n := by exact_mod_cast hn
  have hα : (0 : ℝ)<1/(d : ℝ) := by positivity
  have hpow := Real.rpow_le_rpow (pow_nonneg hb _) hn' hα.le
  rw [one_div,Real.pow_rpow_inv_natCast hb hd.ne'] at hpow
  have hstrict : (M : ℝ)<((M+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self M
  simpa only [one_div] using hstrict.trans_le hpow

/-- The nearby-height exponent needed when the denominator is at most
`n^A` and the large-parameter range starts at `log a≥n^(1/e)`. -/
def largeParameterHeightCoefficient (C k A e : ℕ) : ℕ :=
  nearbyHeightConstant C k (4*e*(3*A+6))

/-- An explicit natural cutoff for the large-parameter range. -/
def largeParameterCutoff (C k A e : ℕ) : ℕ :=
  max 2 ((11+4*A*e+largeParameterHeightCoefficient C k A e)^(2*e))

/-- The four-fiber argument with a closed natural cutoff and reciprocal
natural exponent. -/
theorem rational_large_parameter_explicit {C e : ℕ} (k A : ℕ)
    (hC : 1≤C) (he : 0<e)
    (hEstimate : ExponentialPrimeLogarithmEstimate (C : ℝ) k)
    (n a b : ℕ) (hn : largeParameterCutoff C k A e≤n)
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b)
    (hden : (b : ℝ)≤(n : ℝ)^(A : ℝ))
    (hlarge : (n : ℝ)^(1/(e : ℝ))≤log a) :
    Irreducible (scaledH n (a : ℚ) b) := by
  let d : ℝ := 3*(A : ℝ)+6
  let t : ℝ := 1/(2*(e : ℝ))
  let η : ℝ := 1/((4*e*(3*A+6) : ℕ) : ℝ)
  let D : ℝ := largeParameterHeightCoefficient C k A e
  have he' : (0 : ℝ)<e := by exact_mod_cast he
  have hd : 0<d := by dsimp [d]; positivity
  have ht : 0<t := by dsimp [t]; positivity
  have hη : 0<η := by dsimp [η]; positivity
  have hdη : d*(2*η)=t := by dsimp [d,η,t]; push_cast; field_simp; ring
  have htt : t+t=1/(e : ℝ) := by dsimp [t]; field_simp; ring
  have hindex : 0<4*e*(3*A+6) := by positivity
  have hD : 1≤D := by
    dsimp [D,largeParameterHeightCoefficient]
    exact_mod_cast nearbyHeightConstant_pos k hC hindex
  have hheight (x h : ℕ) (hx : 0<x) (hh : 0<h) :
      log x≤2*log h+2+D*((radical (x*(x+h)) : ℕ) : ℝ)^(2*η) := by
    have hz := nearby_height_explicit k hC hindex hEstimate x h hx hh
    simpa only [D,largeParameterHeightCoefficient,η,mul_one_div] using hz
  let M : ℝ := 10+2*(A : ℝ)/t+D
  have hMcast : M=((10+4*A*e+largeParameterHeightCoefficient C k A e : ℕ) : ℝ) := by
    dsimp [M,t,D]
    push_cast
    field_simp
    ring
  have hnM : (10+4*A*e+largeParameterHeightCoefficient C k A e+1)^(2*e)≤n := by
    have hx := (le_max_right 2 ((11+4*A*e+largeParameterHeightCoefficient C k A e)^(2*e))).trans hn
    have heq : 10+4*A*e+largeParameterHeightCoefficient C k A e+1=
        11+4*A*e+largeParameterHeightCoefficient C k A e := by omega
    simpa only [heq] using hx
  have hcut : M<(n : ℝ)^t := by
    rw [hMcast]
    simpa only [t,Nat.cast_mul,Nat.cast_ofNat] using
      constant_lt_rpow_of_power_threshold (by omega : 0<2*e) hnM
  change max 2 _≤n at hn
  have hn2 : 2≤n := (le_max_left _ _).trans hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  let Z := (n:ℝ)^t
  have hZ : 1 ≤ Z := Real.one_le_rpow hn1 ht.le
  have hZpos : 0 < Z := by linarith
  have hZbig : M < Z := hcut
  have hZ2 : (n:ℝ)^(1/(e : ℝ)) = Z*Z := by
    rw [← htt,Real.rpow_add hn']
  by_contra hred
  obtain ⟨i,j,hij,hj,hrad⟩ := four_fiber_prime_support hn2 ha hb hab hred
  let x := a+i*b
  let h := (j-i)*b
  have hdij : 0 < j-i := by omega
  have hx : 0<x := by dsimp [x]; omega
  have hh : 0<h := Nat.mul_pos hdij hb
  have hxy : x+h=a+j*b := by
    dsimp [x,h]
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hij.le]
  have hfit := hheight x h hx hh
  rw [hxy] at hfit
  have hxa : a ≤ x := Nat.le_add_right _ _
  have hala : log a ≤ log x := Real.log_le_log ha' (by exact_mod_cast hxa)
  have hhnat : h ≤ 3*b := Nat.mul_le_mul_right b (by omega)
  have hhlog := Real.log_le_log (show (0:ℝ)<h by exact_mod_cast hh)
    (show (h:ℝ) ≤ 3*b by exact_mod_cast hhnat)
  rw [Real.log_mul (by norm_num) hb'.ne'] at hhlog
  have hblog := Real.log_le_log hb' hden
  rw [Real.log_rpow hn'] at hblog
  have hlog3 : log (3:ℝ) ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (x:=(3:ℝ)) (by norm_num)]
  have hblog' : log h ≤ 2+(A : ℝ)*log n := by linarith
  have hr : ((radical (x*(a+j*b)):ℕ):ℝ) ≤ (n:ℝ)^d := by
    have hcast : ((radical (x*(a+j*b)):ℕ):ℝ) ≤ (b:ℝ)^3*(n:ℝ)^6 := by
      exact_mod_cast hrad.le
    calc
      _ ≤ (b:ℝ)^3*(n:ℝ)^6 := hcast
      _ ≤ ((n:ℝ)^(A : ℝ))^3*(n:ℝ)^6 := by gcongr
      _ = _ := by
        dsimp only [d]
        rw [Real.rpow_add hn', mul_comm 3 (A : ℝ), ← Real.rpow_mul_natCast hn'.le (A : ℝ) 3]
        norm_num
  have hradpow := Real.rpow_le_rpow (by positivity) hr (show 0≤2*η by positivity)
  rw [← Real.rpow_mul hn'.le, hdη] at hradpow
  have hdprod := mul_le_mul_of_nonneg_left hradpow (show 0≤D by linarith)
  change D*_ ≤ D*Z at hdprod
  have hln : log n ≤ Z/t := Real.log_le_rpow_div hn'.le ht
  have hlogh : 2*log h ≤ 4+(2*(A : ℝ)/t)*Z := by
    have hscaled := mul_le_mul_of_nonneg_left hln (show (0 : ℝ)≤A by positivity)
    calc 2*log h ≤ 4+2*(A*(Z/t)) := by linarith
         _ = _ := by ring
  have hbnd : log a ≤ M*Z := by
    dsimp only [M]
    linarith
  have hcontra : log a < Z*Z := hbnd.trans_lt (mul_lt_mul_of_pos_right hZbig hZpos)
  exact hcontra.not_ge (hZ2 ▸ hlarge)

/-- Fully explicit nearby-height coefficient for the scalar estimate
actually proved in the repository and the exponent used for ε=1/8. -/
def integralNearbyHeightCoefficient : ℕ := nearbyHeightConstant Slab.scalarNaturalCoefficient 4 192

/-- Literal nearby-height bound for the proved scalar coefficient. -/
theorem integral_nearby_height_explicit (x h : ℕ) (hx : 0<x) (hh : 0<h) :
    log x≤2*log h+2+(integralNearbyHeightCoefficient : ℝ)*
      ((radical (x*(x+h)) : ℕ) : ℝ)^(1/96 : ℝ) := by
  have hC : 1≤Slab.scalarNaturalCoefficient := le_trans (by decide) Slab.scalarNaturalCoefficient_ge_two
  have ht := nearby_height_explicit 4 hC (by decide : 0<192)
    Slab.exponential_prime_logarithm_estimate_nat x h hx hh
  norm_num only [show (192 : ℝ)=192 by rfl,show (2 : ℝ)/192=1/96 by norm_num] at ht
  exact ht

/-- A closed natural cutoff for the large integral-parameter branch. -/
def integralLargeParameterCutoff : ℕ := max 2 ((11+integralNearbyHeightCoefficient)^16)

theorem largeParameterCutoff_zero_eight (C k : ℕ) :
    largeParameterCutoff C k 0 8=max 2 ((11+nearbyHeightConstant C k 192)^16) := by
  simp only [largeParameterCutoff,largeParameterHeightCoefficient,Nat.mul_zero,Nat.zero_mul,
    Nat.add_zero,show 4*8*(3*0+6)=192 by norm_num,show 2*8=16 by norm_num]

theorem integral_large_parameter_of_scalar {C : ℕ} (k : ℕ)
    (hC : 1≤C) (hEstimate : ExponentialPrimeLogarithmEstimate (C : ℝ) k)
    (n s : ℕ) (hn : max 2 ((11+nearbyHeightConstant C k 192)^16)≤n)
    (hs : 0<s) (hlarge : (n : ℝ)^(1/8 : ℝ)≤log s) : Irreducible (H n (s : ℚ)) := by
  have hn' : largeParameterCutoff C k 0 8≤n := by
    rw [largeParameterCutoff_zero_eight]
    exact hn
  have hi := rational_large_parameter_explicit k 0 hC (by decide : 0<8)
    hEstimate n s 1 hn' hs (by decide) (by simp) (by simp) hlarge
  have hh : scaledH n (s : ℚ) 1=H n (s : ℚ) := by simpa using scaledH_mul n (s : ℚ) 1
  simpa only [Nat.cast_one,hh] using hi

theorem integral_large_parameter_explicit (n s : ℕ)
    (hn : max 2 ((11+nearbyHeightConstant Slab.scalarNaturalCoefficient 4 192)^16)≤n)
    (hs : 0<s) (hlarge : (n : ℝ)^(1/8 : ℝ)≤log s) : Irreducible (H n (s : ℚ)) :=
  integral_large_parameter_of_scalar 4 (le_trans (by decide) Slab.scalarNaturalCoefficient_ge_two)
    Slab.exponential_prime_logarithm_estimate_nat n s hn hs hlarge

/-- The effective large-parameter output in the form used by uniform
irreducibility: every reducible specialization lies below `n^(1/8)`. -/
theorem reducible_height_explicit (n s : ℕ)
    (hn : max 2 ((11+nearbyHeightConstant Slab.scalarNaturalCoefficient 4 192)^16)≤n) (hs : 0<s)
    (hred : ¬Irreducible (H n (s : ℚ))) : log s<(n : ℝ)^(1/8 : ℝ) := by
  by_contra! hbig
  exact hred (integral_large_parameter_explicit n s hn hs hbig)

/-- Uniform irreducibility with only the small-parameter cutoff left
existential. The scalar large-parameter coefficient and threshold are
closed natural expressions. -/
theorem uniform_irreducible_explicit_large_of_scalar {C : ℕ} (k : ℕ)
    (hC : 1≤C) (hEstimate : ExponentialPrimeLogarithmEstimate (C : ℝ) k) :
    ∃ Ns : ℕ, ∀ n s : ℕ,
      max (max 2 ((11+nearbyHeightConstant C k 192)^16)) (max Ns (3^10000))≤n →
      0<s → Irreducible (H n (s : ℚ)) := by
  obtain ⟨Ns,hsmall⟩ := exists_small_parameter_irreducible
  refine ⟨Ns,?_⟩
  intro n s hn hs
  have hexp : 3^10000≤n := (le_max_right Ns _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hn0,hu⟩ := log_degree_of_exp_threshold hexp
  apply irreducible_from_two_estimates n s hn0 hs hu
  · exact hsmall n s ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) hs
  · intro hred
    by_contra! hlarge
    exact hred (integral_large_parameter_of_scalar k hC hEstimate n s
      ((le_max_left _ _).trans hn) hs hlarge)

/-- Unconditional uniform irreducibility whose only unspecified degree
constant comes from the proved small-parameter theorem. -/
theorem uniform_irreducible_with_explicit_large_cutoff :
    ∃ Ns : ℕ, ∀ n s : ℕ,
      max (max 2 ((11+nearbyHeightConstant Slab.scalarNaturalCoefficient 4 192)^16))
        (max Ns (3^10000))≤n → 0<s → Irreducible (H n (s : ℚ)) :=
  uniform_irreducible_explicit_large_of_scalar 4
    (le_trans (by decide) Slab.scalarNaturalCoefficient_ge_two)
    Slab.exponential_prime_logarithm_estimate_nat

end Laguerre.EffectiveCutoff
