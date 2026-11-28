import Laguerre.UniformIrreducibility

/-!
# Unconditional irreducibility through the quarter-root height range

The Farey dichotomy already applies up to the boundary
`log (s+n) / log n ≤ (n/4800)^(1/4)`. In this range its second
alternative is impossible, while the Padé tangent bound excludes its
first alternative. This gives an unconditional enlargement of the
previous eighth-root range. No logarithmic-form estimate is assumed.
-/

namespace Laguerre

/-- At the explicit logarithmic degree threshold, the tangent lower
bound exceeds `4800` throughout the closed Farey height range. -/
theorem quarter_root_tangent_comparison {n A : ℝ} (hn : 0 < n)
    (hu : 10000 ≤ Real.log n) (hA : 0 < A)
    (hheight : A ≤ (n/4800)^(1/4:ℝ)) :
    4800 < n/(16*A) := by
  let t := (n/4800)^(1/4:ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht4 : t^4 = n/4800 := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hexp := Real.pow_div_factorial_le_exp
    (x := Real.log n) (by linarith) 2
  rw [Real.exp_log hn] at hexp
  norm_num at hexp
  have hnlarge : 388800 < n := by nlinarith
  have ht3 : 3 < t := by
    by_contra! h
    have hpow := pow_le_pow_left₀ ht.le h 4
    norm_num at hpow
    nlinarith
  have htcube : 16 < t^3 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) ht3.le 3
    norm_num at hpow
    linarith
  have hnscale : 76800*t < n := by
    have hmul := mul_pos ht (show 0 < t^3-16 by linarith)
    nlinarith [ht4]
  apply (lt_div_iff₀ (by positivity : 0 < 16*A)).mpr
  change A ≤ t at hheight
  nlinarith

/-- In the large-parameter range the original polynomial is irreducible
whenever its normalized logarithmic height is at most the Farey cutoff.
Every local occupation, energy, and tangent estimate is supplied internally. -/
theorem large_parameter_irreducible_of_quarter_root_height {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hu : 10000 ≤ Real.log (n:ℝ))
    (hbig : (n:ℝ)^(5/2:ℝ) ≤ s)
    (hheight : Real.log ((s:ℝ)+n)/Real.log n ≤ ((n:ℝ)/4800)^(1/4:ℝ)) :
    Irreducible (H n (s:ℚ)) := by
  by_contra hr
  obtain ⟨d,hd⟩ := exists_smallFactor n s hn hr
  rcases farey_smallFactor hn hs hu hbig hd with hdsmall | hlarge
  · obtain ⟨hdpos,_,f,hf,rfl,hdiv⟩ := hd
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hlogn : 0 < Real.log (n:ℝ) := by linarith
    have hn1 : (1:ℝ) < n := (Real.log_pos_iff hn'.le).mp hlogn
    have hs' : (0:ℝ) < s := by exact_mod_cast hs
    have hA : 0 < Real.log ((s:ℝ)+n)/Real.log n :=
      div_pos (Real.log_pos (by linarith)) hlogn
    have hbound := quarter_root_tangent_comparison hn' hu hA hheight
    have hdegree := tangent_factor_degree hn hs hu hbig hf hdiv hdpos
    have hsmall : (f.natDegree:ℝ) < 4800 := by exact_mod_cast hdsmall
    linarith
  · exact (not_lt_of_ge hheight) hlarge

/-- The full quarter-root height range, including small parameters, has
an unconditional degree threshold independent of the positive parameter. -/
theorem exists_quarter_root_height_irreducible :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Real.log ((s:ℝ)+n)/Real.log n ≤ ((n:ℝ)/4800)^(1/4:ℝ) →
      Irreducible (H n (s:ℚ)) := by
  obtain ⟨Nsmall,hsmall⟩ := exists_small_parameter_irreducible
  refine ⟨max Nsmall (3^10000),?_⟩
  intro n s hn hs hheight
  rcases lt_or_ge (s:ℝ) ((n:ℝ)^(5/2:ℝ)) with hlow | hhigh
  · exact hsmall n s ((le_max_left ..).trans hn) hs hlow
  · obtain ⟨hn0,hu⟩ := log_degree_of_exp_threshold ((le_max_right ..).trans hn)
    exact large_parameter_irreducible_of_quarter_root_height hn0 hs hu hhigh hheight

/-- A convenient parameter-only bound implies the normalized Farey
cutoff. The absolute degree condition here is elementary and explicit. -/
theorem log_quotient_le_quarter_of_parameter_height {n s : ℕ}
    (hn : 32^4 ≤ n) (hs : 0 < s)
    (hheight : Real.log (s:ℝ) ≤ (n:ℝ)^(1/4:ℝ)*Real.log n/16) :
    Real.log ((s:ℝ)+n)/Real.log n ≤ ((n:ℝ)/4800)^(1/4:ℝ) := by
  have hnlarge : (32:ℝ)^4 ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by nlinarith
  have hn1 : (1:ℝ) < n := by nlinarith
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hu : 0 < Real.log (n:ℝ) := Real.log_pos hn1
  let x := (n:ℝ)^(1/4:ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos hn' _
  have hx4 : x^4 = n := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
  have hx32 : 32 ≤ x := by
    by_contra! h
    have hpow := pow_lt_pow_left₀ h hx.le (by decide : (4:ℕ) ≠ 0)
    nlinarith
  let T := x*Real.log (n:ℝ)/16
  have huT : Real.log (n:ℝ) ≤ T := by
    dsimp [T]
    nlinarith
  have hsT : (s:ℝ) ≤ Real.exp T :=
    (Real.log_le_iff_le_exp hs').mp hheight
  have hnT : (n:ℝ) ≤ Real.exp T :=
    (Real.log_le_iff_le_exp hn').mp huT
  have hsum : Real.log ((s:ℝ)+n) ≤ T+Real.log 2 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    linarith
  have hlog2 : Real.log (2:ℝ) ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hnorm : Real.log ((s:ℝ)+n)/Real.log n ≤ x/10 := by
    apply (div_le_iff₀ hu).mpr
    dsimp [T] at hsum
    nlinarith
  let t := ((n:ℝ)/4800)^(1/4:ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht4 : t^4 = (n:ℝ)/4800 := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hxt : x/10 < t := by
    by_contra! h
    have hpow := pow_le_pow_left₀ ht.le h 4
    rw [div_pow] at hpow
    nlinarith [hx4,ht4]
  exact hnorm.trans hxt.le

/-- An explicit, simpler form of the unconditional height range:
`s ≤ exp (n^(1/4) log n / 16)` once the degree is sufficiently large. -/
theorem exists_quarter_parameter_irreducible :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Real.log (s:ℝ) ≤ (n:ℝ)^(1/4:ℝ)*Real.log n/16 →
      Irreducible (H n (s:ℚ)) := by
  obtain ⟨N,hN⟩ := exists_quarter_root_height_irreducible
  refine ⟨max N (32^4),?_⟩
  intro n s hn hs hh
  exact hN n s ((le_max_left ..).trans hn) hs
    (log_quotient_le_quarter_of_parameter_height ((le_max_right ..).trans hn) hs hh)

end Laguerre
