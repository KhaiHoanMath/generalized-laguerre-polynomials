import Laguerre.UniformArithmetic
import Laguerre.PrimeSupportSharp
import Laguerre.PrimeIntervals
import Laguerre.PrimeSquare
import Laguerre.SmallParameterHeight

/-!
# The small-parameter arithmetic argument

The only geometric input in this module is a common root-modulus gap of
`n/4`. The prime-support estimates, the Padé degree bound, and the shrinking
prime-interval estimate are proved consequences of the existing development.
The constants are deliberately relaxed, since the conclusion is eventual.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset Real Filter Asymptotics

/-- The truncated Padé contribution is bounded by the reciprocal-predecessor
sum over the prime support of the constant coefficient. -/
theorem truncatedPrimeSum_div_le_primeSupport {d : ℕ} (hd : 0 < d) (k : ℕ) :
    truncatedPrimeSum d k / d ≤
      ∑ p ∈ k.primeFactors, Real.log p / ((p : ℝ)-1) := by
  have hterm (p : ℕ) (hp : p ∈ k.primeFactors) :
      min (k.factorization p : ℝ) ((d:ℝ)/((p:ℝ)-1)) * Real.log p ≤
      (d:ℝ) * (Real.log p/((p:ℝ)-1)) := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (k.factorization p : ℝ)
      ((d:ℝ)/((p:ℝ)-1))) (Real.log_nonneg (show (1:ℝ) ≤ p by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    calc
      _ ≤ ((d:ℝ)/((p:ℝ)-1)) * Real.log p := h
      _ = _ := by ring
  have hsum := sum_le_sum (s := k.primeFactors) hterm
  rw [← mul_sum] at hsum
  exact (div_le_iff₀ (show (0:ℝ) < d by exact_mod_cast hd)).mpr
    (by simpa only [truncatedPrimeSum, mul_comm] using hsum)

private theorem support_weight_le_one {x : ℝ} {k : ℕ}
    (hx : 100000 < x) (hlog : 2*Real.log 100000 ≤ Real.log x)
    (hslow : Real.log x ≤ Real.sqrt x/8)
    (hk : Real.log k ≤ x/100000) :
    (k.primeFactors.card : ℝ) * (4*Real.log x) / (x+1) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hX : 1 < x/100000 := by linarith
  have hLX : 0 < Real.log (x/100000) := Real.log_pos hX
  have hLXlower : Real.log x/2 ≤ Real.log (x/100000) := by
    rw [Real.log_div hx0.ne' (by norm_num)]
    linarith
  have hc := primeSupport_card_le_sqrt hX hk
  have hsqrt : Real.sqrt (x/100000) ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (by linarith)
  have hfirst : Real.sqrt (x/100000) * (4*Real.log x) ≤ x/2 := by
    have hh := mul_le_mul_of_nonneg_right hsqrt (by positivity : 0 ≤ 4*Real.log x)
    have hh' := mul_le_mul_of_nonneg_left hslow (Real.sqrt_nonneg x)
    nlinarith [Real.sq_sqrt hx0.le]
  have hsecond : (2*(x/100000)/Real.log (x/100000)) * (4*Real.log x) ≤
      16*x/100000 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hLX]
    nlinarith [mul_le_mul_of_nonneg_left hLXlower hx0.le]
  apply (div_le_one (by linarith : 0 < x+1)).mpr
  have hh := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*Real.log x)
  rw [add_mul] at hh
  linarith

private theorem eventually_support_weight_le_one :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Real.log k ≤ (n:ℝ)/100000 →
      (k.primeFactors.card : ℝ) * (4*Real.log n) / ((n:ℝ)+1) ≤ 1 := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/8)).filter_mono hcast
  filter_upwards [hcast.eventually_gt_atTop 100000,
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop (2*Real.log 100000),
    hslow] with n hn hln hs
  have hs' : Real.log (n:ℝ) ≤ Real.sqrt n/8 := by
    change ‖Real.log (n:ℝ)‖ ≤ 1/8 * ‖(n:ℝ)^(1/2:ℝ)‖ at hs
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.sqrt_eq_rpow] at hs
    linarith
  exact fun k hk => support_weight_le_one hn hln hs' hk

private theorem log_100000_gt_eight : (8:ℝ) < Real.log 100000 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  have h := Real.exp_one_lt_d9
  have he : Real.exp (1:ℝ) < 3 := by linarith
  have hp := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num : (8:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  linarith

/-- A gap of `n/4` forces every nonconstant monic factor to have degree
greater than `n/(400000 log n)` throughout a polynomial-height range. -/
theorem eventually_small_factor_degree_of_gap :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      Real.log ((s:ℝ)+n) ≤ 4*Real.log n →
      (∀ z : ℂ, (H n (s:ℂ)).IsRoot z → (n:ℝ)/4 < ‖z‖-(s:ℝ)+1) →
      ∀ f : ℚ[X], f.Monic → f ∣ H n (s:ℚ) → 0 < f.natDegree →
        (n:ℝ)/(400000*Real.log n) < f.natDegree := by
  filter_upwards [eventually_support_weight_le_one, eventually_gt_atTop 100000]
    with n hweight hn
  intro s hs hheight hgap f hf hdiv hd
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let k := (f.coeff 0).num.natAbs
  by_contra! hdeg
  have hdeg' : (f.natDegree:ℝ)*(400000*Real.log n) ≤ n :=
    (le_div_iff₀ (by positivity)).mp hdeg
  have hk : Real.log k ≤ (n:ℝ)/100000 := by
    have hc := factor_log_constant_le hn2 hs hf hdiv
    have hh := mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg f.natDegree : (0:ℝ) ≤ _)
    change Real.log k ≤ _ at hc
    nlinarith
  have hX : 1 ≤ (n:ℝ)/100000 := by
    have hh : (100000:ℝ) ≤ n := by exact_mod_cast (show 100000 ≤ n by omega)
    linarith
  have hT := (truncatedPrimeSum_div_le_primeSupport hd k).trans
    (primeSupport_log_div_pred_le_log_height hX hk)
  rw [Real.log_div hn0.ne' (by norm_num)] at hT
  have hslog : Real.log (s:ℝ) ≤ 4*Real.log n := by
    exact (Real.log_le_log (by exact_mod_cast hs) (le_add_of_nonneg_right (Nat.cast_nonneg n))).trans hheight
  have hw : (k.primeFactors.card:ℝ)*Real.log s/((n:ℝ)+1) ≤ 1 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hslog (by positivity))
      (by positivity)).trans (hweight k hk)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hg : ∀ z : ℂ, (H n ((r:ℂ)+1)).IsRoot z → (n:ℝ)/4 < ‖z‖-(r:ℝ) := by
    intro z hz
    have h := hgap z (by simpa using hz)
    push_cast at h
    linarith
  have hp := pade_gap_budget_rational n r f hf (by simpa using hdiv) hd
    (show (0:ℝ) < (n:ℝ)/4 by positivity) hg
  change Real.log ((n:ℝ)/4) < truncatedPrimeSum f.natDegree k / f.natDegree +
    (k.primeFactors.card:ℝ)*Real.log ((r:ℝ)+1)/((n:ℝ)+1) at hp
  rw [Real.log_div hn0.ne' (by norm_num)] at hp
  push_cast at hw
  have hfour : Real.log (4:ℝ) ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [log_100000_gt_eight]

private theorem square_interval_real_bound {n m s d : ℝ}
    (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hsum : m+d=n) (hhalf : n ≤ 2*m) :
    (s+n)/m^2-s/n^2+2 ≤ 6*s*d/n^3+6 := by
  have hn0 : 0 < n := by linarith
  have hsq : n^2 ≤ 4*m^2 := by nlinarith
  have hfactor : (n+m)*n ≤ 6*m^2 := by
    have h₁ : n+m ≤ 3*m := by linarith
    have h₂ := mul_le_mul h₁ hhalf hn0.le (by positivity : (0:ℝ)≤3*m)
    nlinarith
  have hkey : (n^2-m^2)*n ≤ 6*d*m^2 := by
    have hh := mul_le_mul_of_nonneg_left hfactor hd
    nlinarith [hsum]
  have hratio : (n^2-m^2)/(m^2*n^2) ≤ 6*d/n^3 := by
    apply (div_le_div_iff₀ (by positivity : 0 < m^2*n^2) (by positivity : 0 < n^3)).mpr
    convert mul_le_mul_of_nonneg_right hkey (sq_nonneg n) using 1 <;> ring
  have hmain := mul_le_mul_of_nonneg_left hratio hs
  have htail : n/m^2 ≤ 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
    nlinarith
  have heq : (s+n)/m^2-s/n^2+2 = s*((n^2-m^2)/(m^2*n^2))+n/m^2+2 := by
    field_simp
    ring
  rw [heq]
  have hmain' : s*((n^2-m^2)/(m^2*n^2)) ≤ 6*s*d/n^3 := by
    calc
      _ ≤ s*(6*d/n^3) := hmain
      _ = _ := by ring
  linarith

/-- The floor-function prime-square count has an upper bound proportional
to `s*d/n^3`, with an absolute rounding allowance. -/
theorem prime_square_count_real_six {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    {f : ℚ[X]} (hf : f ∣ H n (s:ℚ)) (hd0 : 0 < f.natDegree)
    (hd : 2*f.natDegree ≤ n) :
    ((n.primeCounting-(n-f.natDegree).primeCounting:ℕ):ℝ) ≤
      6*(s:ℝ)*f.natDegree/(n:ℝ)^3+6 := by
  let d := f.natDegree
  let m := n-d
  let a := (s+n-1)/(n-d+1)^2
  let b := (s-1)/n^2
  have hm : 0 < m := by dsimp [m,d]; omega
  have ha : 0 < (n-d+1)^2 := by positivity
  have han : n-d+1 ≤ n := by dsimp [d]; omega
  have hba : b ≤ a := Nat.div_le_div (by omega) (Nat.pow_le_pow_left han 2) ha.ne'
  have hcount := prime_square_count hn hs hf (by omega : f.natDegree ≤ n/2)
  change n.primeCounting-(n-d).primeCounting ≤ a+1-(b+1) at hcount
  rw [Nat.add_sub_add_right] at hcount
  have hcount' : ((n.primeCounting-(n-d).primeCounting:ℕ):ℝ) ≤ (a:ℝ)-(b:ℝ) := by
    exact_mod_cast (Nat.cast_le.mpr hcount :
      ((n.primeCounting-(n-d).primeCounting:ℕ):ℝ) ≤ ((a-b:ℕ):ℝ))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hA : (a:ℝ) ≤ ((s:ℝ)+n)/(m:ℝ)^2 := by
    have hh : (a:ℝ) ≤ ((s+n-1:ℕ):ℝ)/((n-d+1:ℕ):ℝ)^2 := by
      simpa only [a, Nat.cast_pow] using (Nat.cast_div_le (m := s+n-1) (n := (n-d+1)^2) :
        (((s+n-1)/(n-d+1)^2:ℕ):ℝ) ≤ ((s+n-1:ℕ):ℝ)/(((n-d+1)^2:ℕ):ℝ))
    apply hh.trans
    apply div_le_div₀ (by positivity) (by exact_mod_cast (show s+n-1 ≤ s+n by omega))
      (by positivity : (0:ℝ) < (m:ℝ)^2)
    exact_mod_cast (Nat.pow_le_pow_left (by dsimp [m]; omega : m ≤ n-d+1) 2)
  have hB : (s:ℝ)/(n:ℝ)^2-2 ≤ (b:ℝ) := by
    have hh : s-1 < n^2*(b+1) := Nat.lt_mul_div_succ (s-1) (pow_pos hn 2)
    have hh' : (s:ℝ)-1 < (n:ℝ)^2*((b:ℝ)+1) := by
      have hcast := (Nat.cast_lt.mpr hh : ((s-1:ℕ):ℝ) < ((n^2*(b+1):ℕ):ℝ))
      rw [Nat.cast_sub (by omega : 1 ≤ s)] at hcast
      push_cast at hcast
      exact hcast
    have hpow : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    have hbnd : (s:ℝ) ≤ ((b:ℝ)+2)*(n:ℝ)^2 := by nlinarith
    have hdiv := (div_le_iff₀ (sq_pos_of_pos hn0)).mpr hbnd
    linarith
  have hsum : (m:ℝ)+(d:ℝ) = n := by
    exact_mod_cast (Nat.sub_add_cancel (show d ≤ n by dsimp [d]; omega))
  have hhalf : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show n ≤ 2*m by dsimp [m,d]; omega)
  have hreal := square_interval_real_bound hn1 hm0 (Nat.cast_nonneg s) (Nat.cast_nonneg d) hsum hhalf
  change _ ≤ 6*(s:ℝ)*(d:ℝ)/(n:ℝ)^3+6
  linarith

/-- Compatibility form of the prime-square count with the earlier relaxed
constant. The sharper coefficient six is available in
`prime_square_count_real_six`. -/
theorem prime_square_count_real {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    {f : ℚ[X]} (hf : f ∣ H n (s:ℚ)) (hd0 : 0 < f.natDegree)
    (hd : 2*f.natDegree ≤ n) :
    ((n.primeCounting-(n-f.natDegree).primeCounting:ℕ):ℝ) ≤
      8*(s:ℝ)*f.natDegree/(n:ℝ)^3+6 := by
  have h := prime_square_count_real_six hn hs hf hd0 hd
  apply h.trans
  gcongr
  norm_num

/-- In the small-parameter range, the prime-square obstruction gives an
upper interval count of order `d/sqrt n`. -/
theorem prime_square_count_small_parameter {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hsmall : (s:ℝ) < (n:ℝ)^(5/2:ℝ)) {f : ℚ[X]} (hf : f ∣ H n (s:ℚ))
    (hd0 : 0 < f.natDegree) (hd : 2*f.natDegree ≤ n) :
    ((n.primeCounting-(n-f.natDegree).primeCounting:ℕ):ℝ) ≤
      8*(f.natDegree:ℝ)/Real.sqrt n+6 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  have hscale : (s:ℝ)*Real.sqrt n ≤ (n:ℝ)^3 := by
    exact (mul_le_mul_of_nonneg_right hsmall.le hsqrt.le).trans_eq
      (rpow_five_halves_mul_sqrt hn0.le)
  have hterm : 8*(s:ℝ)*f.natDegree/(n:ℝ)^3 ≤ 8*(f.natDegree:ℝ)/Real.sqrt n := by
    apply (div_le_div_iff₀ (pow_pos hn0 3) hsqrt).mpr
    convert mul_le_mul_of_nonneg_left hscale (show 0 ≤ 8*(f.natDegree:ℝ) by positivity) using 1
    ring
  exact (prime_square_count_real hn hs hf hd0 hd).trans (by linarith)

private theorem eventually_small_parameter_comparisons :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      Real.log (n:ℝ) ≤ Real.sqrt n/40 ∧
      (Real.log (n:ℝ))^2 ≤ (n:ℝ)/4000000 := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow := hcast.eventually ((isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 1/2)).bound (by norm_num : (0:ℝ) < 1/40))
  have hsquare := hcast.eventually ((isLittleO_log_rpow_rpow_atTop (2:ℝ)
    (by norm_num : (0:ℝ) < 1)).bound (by norm_num : (0:ℝ) < 1/4000000))
  filter_upwards [eventually_ge_atTop 2, hslow, hsquare] with n hn hs hsq
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [Real.norm_of_nonneg (Real.log_nonneg hn'),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.sqrt_eq_rpow] at hs
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg n)] at hsq
  exact ⟨hn, by linarith, by linarith⟩

/-- The small-parameter irreducibility argument is complete once the
uniform geometric root gap is supplied. No prime-counting, Padé, or
prime-support estimate remains as an assumption. -/
theorem eventually_small_parameter_irreducible_of_gap :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (s:ℝ) < (n:ℝ)^(5/2:ℝ) →
      (∀ z : ℂ, (H n (s:ℂ)).IsRoot z → (n:ℝ)/4 < ‖z‖-(s:ℝ)+1) →
      Irreducible (H n (s:ℚ)) := by
  filter_upwards [eventually_small_factor_degree_of_gap,
    eventually_prime_interval_lower 400000 (by norm_num),
    eventually_small_parameter_comparisons] with n hdegree hprimes hcomp
  obtain ⟨hn,hslow,hsquare⟩ := hcomp
  intro s hs hsmall hgap
  by_contra hirr
  obtain ⟨d,hd0,hd,f,hf,hfd,hdiv⟩ := exists_smallFactor n s (by omega) hirr
  subst d
  have hdl := hdegree s hs (small_parameter_log_height hn hs hsmall) hgap f hf hdiv hd0
  have hpl := hprimes f.natDegree hd hdl
  have hpu := prime_square_count_small_parameter (by omega) hs hsmall hdiv hd0 hd
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hsqrt : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  have hdl' : (n:ℝ) < (f.natDegree:ℝ)*(400000*Real.log n) :=
    (div_lt_iff₀ (by positivity)).mp hdl
  have hdegree_large : 10*Real.log (n:ℝ) < f.natDegree := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hln.le
    nlinarith
  have hterm : 8*(f.natDegree:ℝ)/Real.sqrt n ≤
      (f.natDegree:ℝ)/(5*Real.log n) := by
    apply (div_le_div_iff₀ hsqrt (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hslow (Nat.cast_nonneg f.natDegree : (0:ℝ) ≤ _)
    nlinarith
  have hround : 6 < 3*(f.natDegree:ℝ)/(5*Real.log n) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  have heq : 4*(f.natDegree:ℝ)/(5*Real.log n) =
      (f.natDegree:ℝ)/(5*Real.log n)+3*(f.natDegree:ℝ)/(5*Real.log n) := by ring
  rw [heq] at hpl
  linarith

/-- An absolute degree threshold for the small-parameter theorem,
conditional only on the actual roots satisfying the stated geometric gap. -/
theorem exists_small_parameter_irreducible_of_gap :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (s:ℝ) < (n:ℝ)^(5/2:ℝ) →
      (∀ z : ℂ, (H n (s:ℂ)).IsRoot z → (n:ℝ)/4 < ‖z‖-(s:ℝ)+1) →
      Irreducible (H n (s:ℚ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually_small_parameter_irreducible_of_gap
  exact ⟨N,fun n s hn => hN n hn s⟩

end Laguerre
