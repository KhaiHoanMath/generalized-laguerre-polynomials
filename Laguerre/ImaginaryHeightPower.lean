import Laguerre.ImaginaryPolynomialJets

/-!
# Imaginary block height for larger polynomial height budgets

The analytic and scalar argument permits a general exponent at least four
in the logarithmic coefficient-height budget. In particular, exponent six
is compatible with a direct adjugate lift of the full odd-jet matrix and
the proved seventh-power nearby-node window. This file proves the height
deduction, and does not assert existence or surjectivity of that matrix.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Finset Set ComplexConjugate
open scoped Topology
namespace Interpolation

theorem quadratic_power_estimates_of_exponent {e n b : ℕ} (he : 1 ≤ e) (hn : 4 ≤ n) (hb : b ≤ n)
    {M v : ℝ} (hM₀ : 0 ≤ M) (hv₀ : 0 < v)
    (hM : M ≤ (n : ℝ)^(90*n^e)) (hv : v * (n : ℝ)^(500*n^e) ≤ 1) :
    4 * b * M * v * (2000 * (n : ℝ)^2) < 1 ∧
    2 * b * M * v^2 * (2000 * (n : ℝ)^2)^3 * (1 + 4 * n)^(b-1) *
      (12 * Real.sqrt n) * (36*(n : ℝ))^(b-1) < 1 := by
  let N : ℝ := n
  have h4 : 4 ≤ N := by dsimp [N]; exact_mod_cast hn
  have h1 : 1 < N := by linarith
  have h0 : 0 ≤ N := by linarith
  have hb' : (b : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hb
  have hni : n ≤ n^e := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ e from he))
  have hrad : 2000 * N^2 ≤ N^8 := by
    have h64 := pow_le_pow_left₀ (by norm_num : 0 ≤ (4:ℝ)) h4 6
    calc
      _ ≤ N^6 * N^2 := mul_le_mul_of_nonneg_right (by norm_num at h64; linarith) (sq_nonneg _)
      _ = _ := by ring
  have hsum : 1 + 4*N ≤ N^3 := by
    nlinarith [sq_nonneg N, mul_nonneg (sub_nonneg.mpr h4) (sq_nonneg N),
      mul_nonneg (sub_nonneg.mpr h4) (by linarith : 0 ≤ N+1)]
  have h36 : 36 * N ≤ N^4 := by
    have h64 := pow_le_pow_left₀ (by norm_num : 0 ≤ (4:ℝ)) h4 3
    calc
      _ ≤ N^3 * N := mul_le_mul_of_nonneg_right (by norm_num at h64; linarith) h0
      _ = _ := by ring
  have h12 : 12 * Real.sqrt N ≤ N^3 := by
    have hsqrt : Real.sqrt N ≤ N := by
      nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg N,
        mul_nonneg (sub_nonneg.mpr h4) (by linarith : 0 ≤ N+4)]
    have h16 := pow_le_pow_left₀ (by norm_num : 0 ≤ (4:ℝ)) h4 2
    calc
      _ ≤ N^2 * N := mul_le_mul (by norm_num at h16; linarith) hsqrt (Real.sqrt_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hbase : 1 ≤ N^(500*n^e) := one_le_pow₀ h1.le
  have hv1 : v ≤ 1 :=
    (le_mul_of_one_le_right hv₀.le hbase).trans hv
  have fst : 4 * (b:ℝ) * M * (2000 * N^2) < N^(500*n^e) := by
    calc
      _ ≤ N * N * N^(90*n^e) * N^8 := by gcongr
      _ = N^(1+1+90*n^e+8) := by simp only [pow_add, pow_one]
      _ < _ := pow_lt_pow_right₀ h1 (by omega)
  have coeff :
      2 * b * M * (2000 * N^2)^3 * (1+4*N)^(b-1) *
      (12 * Real.sqrt N) * (36*N)^(b-1) < N^(500*n^e) := by
    calc
      _ ≤ N * N * N^(90*n^e) * (N^8)^3 * (N^3)^(b-1) * N^3 * (N^4)^(b-1) := by
        gcongr
        linarith
      _ = N^(1+1+90*n^e+8*3+3*(b-1)+3+4*(b-1)) := by
        simp only [pow_add, pow_one, pow_mul]
      _ < _ := pow_lt_pow_right₀ h1 (by omega)
  constructor
  · calc
      _ = v * (4 * (b:ℝ) * M * (2000 * N^2)) := by dsimp [N]; ring
      _ < v * N^(500*n^e) := mul_lt_mul_of_pos_left fst hv₀
      _ ≤ 1 := hv
  · let C := 2 * b * M * (2000 * N^2)^3 * (1+4*N)^(b-1) *
      (12 * Real.sqrt N) * (36*N)^(b-1)
    have hc : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ = v^2 * C := by dsimp [C, N]; ring
      _ ≤ v * C := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hv₀.le (sub_nonneg.mpr hv1)]) hc
      _ < v * N^(500*n^e) := mul_lt_mul_of_pos_left coeff hv₀
      _ ≤ 1 := hv


theorem imaginary_jet_parameter_bound_of_exponent {e n b : ℕ} (he : 1 ≤ e) (hn : 4 ≤ n) (hn₂ : n = 2*b)
    {s M v : ℝ} (hs : 0 < s) (hM₀ : 0 ≤ M) (hv₀ : 0 < v) (hvs : v^2 * s = 1)
    (hM : M ≤ Real.exp (90 * (n : ℝ)^e * Real.log n))
    (node ε : Fin b → ℝ) (G : Fin b → Fin b → ℂ) (c : ℤ) (hc : c ≠ 0)
    (hpos : ∀ j, 0 < node j) (hinj : Function.Injective node)
    (hroots : ∀ j, Laguerre.Hermite.hermiteValue ((node j : ℂ) * Complex.I) n = 0)
    (hε : ∀ j, |ε j| = 1)
    (hG : v ≤ oddPartRadius n / 2 → ∀ k j, ‖G k j‖ ≤ 2 * M * v / oddPartRadius n)
    (herr : v ≤ oddPartRadius n / 2 → ∀ (k j : Fin b),
      ‖G k j - (c : ℂ) * ((node j : ℂ)*Complex.I)^(2*k.val+1) * (v : ℂ)‖
      ≤ 2 * M * v^3 / (oddPartRadius n)^3)
    (hN : ∀ k, ∃ m : ℕ, ‖blockDifference ε G k‖^2 = (m : ℝ)) :
    Real.log s < 1000 * (n : ℝ)^e * Real.log n := by
  by_contra! hlarge
  have hnp : 0 < n := by omega
  have hnr : 0 < (n : ℝ) := by positivity
  have hbig : (n : ℝ) ^ (1000*n^e) ≤ s := by
    apply (Real.log_le_log_iff (by positivity) hs).mp
    rw [Real.log_pow]
    push_cast
    linarith
  have hmPow : M ≤ (n : ℝ) ^ (90*n^e) := by
    calc
      _ ≤ _ := hM
      _ = Real.exp (↑(90*n^e : ℕ) * Real.log n) := by push_cast; rfl
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hnr]
  have hh := mul_le_mul_of_nonneg_left hbig (sq_nonneg v)
  rw [hvs, show 1000*n^e = (500*n^e)*2 by omega, pow_mul] at hh
  have hvPow : v * (n : ℝ) ^ (500*n^e) ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < v*(n:ℝ)^(500*n^e)+1 by positivity)]
  obtain ⟨hsmall, hsep⟩ := quadratic_power_estimates_of_exponent he hn (by omega : b ≤ n) hM₀ hv₀ hmPow hvPow
  have hhalf : v ≤ oddPartRadius n / 2 := by
    have h := (quadratic_power_estimates_of_exponent he hn (b := 1) (by omega) (M := 1) zero_le_one hv₀
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))) hvPow).1
    simp only [Nat.cast_one, mul_one] at h
    rw [oddPartRadius, inv_eq_one_div, div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hzero := blockDifference_eq_zero ε G hε (hG hhalf) hN (by
    simpa only [oddPartRadius, div_inv_eq_mul] using hsmall)
  have hmoment := block_odd_moments_small node ε G c hc hv₀ hε (herr hhalf) hzero
  have hnodes (j : Fin b) : node j ^ 2 ≤ 4 * n := by
    have h := Laguerre.Hermite.norm_le_of_hermite_root (hroots j)
    simp [Real.norm_eq_abs, abs_of_pos (hpos j)] at h
    have := pow_le_pow_left₀ (hpos j).le h 2
    nlinarith [Real.sq_sqrt hnr.le]
  have hbound := signed_odd_moment_bound node ε (U := 4*n) (d := 1/(36*(n:ℝ)))
    (L := 1/(12*Real.sqrt n)) (B := 2*b*M*v^2/(oddPartRadius n)^3)
    (by positivity) (by positivity)
    (fun j => by rw [abs_of_pos (hpos j)]; exact (Laguerre.Hermite.lower_bound_positive_node hnp
      (hpos j) (hroots j)).le)
    hε hnodes
    (fun i j hij => (Laguerre.Hermite.lower_bound_squared_node_distance hnp (hpos i)
      (hpos j) (fun eq => hij (hinj eq)) (hroots i) (hroots j)).le)
    (fun k hk => hmoment ⟨k,hk⟩) ⟨0,by omega⟩
  have hρ : oddPartRadius n = (2000 * (n:ℝ)^2)⁻¹ := rfl
  rw [hρ, inv_pow, div_inv_eq_mul] at hbound
  have hweight : 0 < 12 * Real.sqrt n * (36*(n : ℝ))^(b-1) := by positivity
  have h := mul_le_mul_of_nonneg_right hbound hweight.le
  have hnorm : 1 / (12*Real.sqrt n) * (1/(36*(n:ℝ)))^(b-1) *
      (12*Real.sqrt n*(36*(n:ℝ))^(b-1)) = 1 := by
    rw [one_div, one_div, inv_pow]
    field_simp
  rw [hnorm] at h
  apply (not_lt_of_ge h)
  calc
    _ = 2*b*M*v^2*(2000*(n:ℝ)^2)^3*(1+4*n)^(b-1)*(12*Real.sqrt n)*(36*n)^(b-1) := by ring
    _ < 1 := hsep


theorem integralOddPartBound_le_of_exponent {e n : ℕ} (he : 4 ≤ e) (hn : 4≤n) {H : ℝ} (hH0 : 0≤H)
    (hH : H≤Real.exp (80*(n:ℝ)^e*Real.log n)) :
    integralOddPartBound n H≤Real.exp (90*(n:ℝ)^e*Real.log n) := by
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hn1 : (1:ℝ)≤n := by linarith
  have hlog : 0≤Real.log n := Real.log_nonneg hn1
  have hrad : (oddPartRadius n)⁻¹≤(n:ℝ)^8 := by
    have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hn' 6
    norm_num at h6
    unfold oddPartRadius
    rw [inv_inv, show (8:ℕ)=2+6 from rfl, pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg (n:ℝ))]
  have hcount : 3*(n:ℝ)^3≤(n:ℝ)^4 := by
    nlinarith [mul_nonneg (pow_nonneg hn0.le 3) (show 0≤(n:ℝ)-3 by linarith)]
  have hρ0 : 0≤(oddPartRadius n)⁻¹ := by unfold oddPartRadius; positivity
  have hmajor : integralOddPartBound n H ≤
      Real.exp (80*(n:ℝ)^e*Real.log n)*(n:ℝ)^(4+(2*n+1)*n+8*(2*n^2)) := by
    unfold integralOddPartBound
    have hh₁ := mul_le_mul hcount hH hH0 (show 0≤(n:ℝ)^4 by positivity)
    have hh₂ := mul_le_mul_of_nonneg_right hh₁
      (show 0≤(n:ℝ)^((2*n+1)*n) by positivity)
    have hh₃ := mul_le_mul hh₂ (pow_le_pow_left₀ hρ0 hrad (2*n^2))
      (pow_nonneg hρ0 _) (show 0≤(n:ℝ)^4*Real.exp
        (80*(n:ℝ)^e*Real.log n)*(n:ℝ)^((2*n+1)*n) by positivity)
    convert! hh₃ using 1
    simp only [pow_add, pow_mul]
    ring
  apply hmajor.trans
  have hpow : (n:ℝ)^(4+(2*n+1)*n+8*(2*n^2)) =
      Real.exp ((4+(2*n+1)*n+8*(2*n^2):ℕ)*Real.log n) := by
    rw [Real.exp_nat_mul, Real.exp_log hn0]
  rw [hpow, ←Real.exp_add, Real.exp_le_exp]
  have hnum : (4+(2*n+1)*n+8*(2*n^2):ℕ) ≤ 10*n^4 := by
    have hsq : 16≤n^2 := by nlinarith
    have hlin : n≤n^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (n^2) hsq]
  have hnum' : ((4+(2*n+1)*n+8*(2*n^2):ℕ):ℝ)≤10*(n:ℝ)^4 := by
    exact_mod_cast hnum
  have hp : (n:ℝ)^4 ≤ (n:ℝ)^e := pow_le_pow_right₀ hn1 he
  have hnumE : ((4+(2*n+1)*n+8*(2*n^2):ℕ):ℝ) ≤ 10*(n:ℝ)^e := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hnumE hlog]


namespace WeightedJetPolynomial
variable {n : ℕ} (P : WeightedJetPolynomial n (2*n^2))

theorem actual_oddPart_bound_of_exponent {e : ℕ} (he : 4 ≤ e) (hn : 4≤n) {z : ℂ} (f : HermiteDiskBranch n z)
    {H : ℝ} (hH0 : 0≤H) (hH : H≤Real.exp (80*(n:ℝ)^e*Real.log n))
    (hcoeff : ∀ i j, |(P.coefficient i j:ℝ)|≤H)
    {v : ℂ} (hv : v ∈ Metric.sphere (0:ℂ) (oddPartRadius n)) :
    ‖P.oddPart f.value v‖≤Real.exp (90*(n:ℝ)^e*Real.log n) := by
  have hn2 : 2≤n := by omega
  have hρ : 0<oddPartRadius n := by unfold oddPartRadius; positivity
  have hρD := oddPartRadius_lt_hermite_disk hn2
  have hvnorm : ‖v‖=oddPartRadius n := by simpa using hv
  have hρ1 : oddPartRadius n≤1 := by
    have hden : 1/((n:ℝ)+1)≤1 := by apply (div_le_iff₀ (by positivity)).mpr; simp
    exact hρD.le.trans hden
  have hvD : v ∈ hermiteBranchDisk n := mem_hermiteBranchDisk_iff.mpr (hvnorm ▸ hρD)
  have hT : 1≤(n:ℝ)^(2*n+1) := one_le_pow₀ (by exact_mod_cast (show 1≤n by omega))
  have hf := (hermiteScaling_root_norm_lt_power hn2 (hvnorm ▸ hρ1) (f.isRoot v hvD)).le
  have hfn := (hermiteScaling_root_norm_lt_power hn2 (by simpa using hvnorm ▸ hρ1)
    (f.isRoot (-v) (neg_mem_hermiteBranchDisk hvD))).le
  have hraw := P.norm_oddPart_le hH0 hT hcoeff hρ hρ1 hvnorm hf hfn
  have hcount : (n:ℝ)*((2*n^2:ℕ)+1)≤3*(n:ℝ)^3 := by
    push_cast
    have hn' : (4:ℝ)≤n := by exact_mod_cast hn
    nlinarith [mul_nonneg (show (0:ℝ)≤n by positivity)
      (show 0≤(n:ℝ)^2-1 by nlinarith)]
  apply hraw.trans
  apply le_trans _ (integralOddPartBound_le_of_exponent he hn hH0 hH)
  unfold integralOddPartBound
  rw [←pow_mul]
  gcongr


end WeightedJetPolynomial
end Interpolation
namespace RootBlock

theorem imaginary_block_height_of_integral_jets_of_exponent {e n s : ℕ} (he : 1 ≤ e) (hs : 0 < s)
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : B.count = 2) (him : ¬ B.HasRealEmbedding)
    {M v : ℝ} (hM₀ : 0 ≤ M) (hv : 0 < v) (hvs : v^2*(s:ℝ) = 1)
    (hM : M ≤ Real.exp (90*(n:ℝ)^e*Real.log n))
    (node : Fin B.size → ℝ) (F : Fin B.size → Fin B.size → ℂ → ℂ)
    (c : ℤ) (hc₀ : c ≠ 0)
    (hpos : ∀ j, 0 < node j) (hnode : Function.Injective node)
    (hroots : ∀ j, Laguerre.Hermite.hermiteValue ((node j:ℂ)*Complex.I) n = 0)
    (hholo : ∀ k j, DiffContOnCl ℂ (F k j) (Metric.ball 0 (Interpolation.oddPartRadius n)))
    (hbd : ∀ k j w, w ∈ Metric.sphere (0:ℂ) (Interpolation.oddPartRadius n) →
      ‖F k j w‖ ≤ M)
    (hodd : ∀ k j w, w ∈ Metric.ball (0:ℂ) (Interpolation.oddPartRadius n) →
      F k j (-w) = -F k j w)
    (hder : ∀ k j, deriv (F k j) 0 = (c:ℂ)*((node j:ℂ)*Complex.I)^(2*k.val+1))
    (z : Fin B.size → (H n (s:ℚ)).rootSet ℂ)
    (hz : ∀ j, 0 < (z j : ℂ).im) (hinj : Function.Injective z)
    (P : Fin B.size → ℤ[X])
    (hP : ∀ k j, 2*F k j v = aeval (z j : ℂ) (P k) - aeval (conj (z j : ℂ)) (P k)) :
    Real.log s < 1000*(n:ℝ)^e*Real.log n := by
  have hn₂ : n = 2*B.size := by
    have h := B.size_mul_count hf
    simpa only [hc, natDegree_H, Nat.mul_comm] using h.symm
  have hn : 4 ≤ n := by have := B.size_ge_two; omega
  have hρ : 0 < Interpolation.oddPartRadius n := by
    unfold Interpolation.oddPartRadius
    positivity
  apply Interpolation.imaginary_jet_parameter_bound_of_exponent he hn hn₂ (by exact_mod_cast hs)
    hM₀ hv hvs hM node (fun j => B.pairSign (z j)) (fun k j => F k j v)
    c hc₀ hpos hnode hroots (fun j => B.abs_pairSign (z j))
  · intro hsmall k j
    exact (Interpolation.cauchy_odd_part_estimates hρ hM₀ hv.le hsmall
      (hholo k j) (hbd k j) (hodd k j)).1
  · intro hsmall k j
    rw [← hder k j]
    exact (Interpolation.cauchy_odd_part_estimates hρ hM₀ hv.le hsmall
      (hholo k j) (hbd k j) (hodd k j)).2
  · intro k
    exact B.blockDifference_norm_sq_of_actual_block hf hc him z hz hinj
      (fun k j => F k j v) k (P k) (hP k)


theorem imaginary_block_height_of_polynomial_jets_on_disk_of_exponent {e n s : ℕ} (he : 4 ≤ e)
    (hs : 0<s) (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : B.count=2) (him : ¬ B.HasRealEmbedding)
    (node : Fin B.size → ℝ) (hpos : ∀j,0<node j) (hnode : Function.Injective node)
    (hroots : ∀j,Hermite.hermiteValue ((node j:ℂ)*I) n=0)
    (f : ∀j : Fin B.size,HermiteDiskBranch n ((node j:ℂ)*I))
    (P : Fin B.size → Interpolation.WeightedJetPolynomial n (2*n^2))
    (c : ℤ) (hc₀ : c≠0)
    (hheight : ∀ k i j, |((P k).coefficient i j:ℝ)|≤
      Real.exp (80*(n:ℝ)^e*Real.log n))
    (hcancel : ∀ k j ℓ, ℓ<2*n^2 → Odd ℓ →
      iteratedDeriv ℓ ((P k).clearedOdd (f j).value) 0=0)
    (htarget : ∀ k j,
      iteratedDeriv (2*n^2+1) ((P k).clearedOdd (f j).value) 0 /
        ((2*n^2+1).factorial:ℂ)=(c:ℂ)*((node j:ℂ)*I)^(2*k.val+1))
    {v : ℝ} (hv : 0<v) (hvs : v^2*(s:ℝ)=1)
    (hvD : (v:ℂ) ∈ hermiteBranchDisk n) :
    Real.log s<1000*(n:ℝ)^e*Real.log n := by
  have hn₂ : n=2*B.size := by
    have h := B.size_mul_count hf
    simpa only [hc,natDegree_H,Nat.mul_comm] using h.symm
  have hn : 4≤n := by have := B.size_ge_two; omega
  have hn0 : 0<n := by omega
  have hn2 : 2≤n := by omega
  have hD : Even (2*n^2) := even_two_mul _
  have hvC : (v:ℂ)≠0 := by exact_mod_cast hv.ne'
  have hvsC : (v:ℂ)^2*(s:ℂ)=1 := by exact_mod_cast hvs
  have hparam : ((v:ℂ)⁻¹)^2=(s:ℂ) := by
    field_simp
    linear_combination -hvsC
  have hr (j : Fin B.size) :
      (H n (s:ℂ)).IsRoot (hermiteUncentered (f j).value (v:ℂ)) := by
    rw [←hparam]
    exact (hermiteScaling_isRoot_iff hvC).mp ((f j).isRoot _ hvD)
  have hp (j : Fin B.size) :
      0<(hermiteUncentered (f j).value (v:ℂ)).im := by
    have hi := (f j).im_pos_real hn0 (by simp) (by simpa using hpos j) hvD
    have he : (hermiteUncentered (f j).value (v:ℂ)).im=((f j).value (v:ℂ)).im / v := by
      simp [hermiteUncentered, ←Complex.ofReal_inv, ←Complex.ofReal_pow]
    rw [he]
    exact div_pos hi hv
  have hi : Function.Injective (fun j => hermiteUncentered (f j).value (v:ℂ)) := by
    intro i j he
    apply hnode
    have hval : (f i).value (v:ℂ)=(f j).value (v:ℂ) :=
      (div_left_inj' hvC).mp (sub_left_injective he)
    have hinit := (f i).initial_eq_of_value_eq hn0 (f j) hvD hval
    have him := congrArg Complex.im hinit
    simpa using him
  have hz (j : Fin B.size) :
      hermiteUncentered (f j).value (v:ℂ) ∈ (H n (s:ℚ)).rootSet ℂ := by
    apply (Polynomial.mem_rootSet_of_ne (monic_H n (s:ℚ)).ne_zero).mpr
    simpa only [←Polynomial.eval_map_algebraMap,map_H,map_natCast] using (hr j).eq_zero
  let z : Fin B.size → (H n (s:ℚ)).rootSet ℂ := fun j => ⟨_,hz j⟩
  apply B.imaginary_block_height_of_integral_jets_of_exponent (by omega : 1 ≤ e) hs hf hc him
    (M := Real.exp (90*(n:ℝ)^e*Real.log n)) (Real.exp_pos _).le hv hvs le_rfl
    node (fun k j => (P k).oddPart (f j).value) c hc₀ hpos hnode hroots
    (fun k j => (P k).oddPart_diffContOnCl hn2 hD (f j).analytic (hcancel k j))
    (fun k j w hw => (P k).actual_oddPart_bound_of_exponent he hn (f j)
      (Real.exp_pos _).le le_rfl (hheight k) hw)
    (fun k j w _ => (P k).oddPart_odd hD (f j).value w)
    (fun k j => ((P k).oddPart_analytic_derivative hD
      (f j).analytic (hcancel k j)).2.deriv.trans (htarget k j))
    z hp (fun i j he => hi (congrArg Subtype.val he))
    (fun k => (P k).specialize (s:ℤ))
  intro k j
  have he := (P k).twice_oddPart_eq_specialize hD (f j).value hvC
    (s := (s:ℤ)) (by simpa using hparam)
  rw [(f j).uncentered_pair_conjugate hn0 (by simp) hvD] at he
  exact he


theorem imaginary_block_height_of_finite_polynomial_jets_of_exponent {e n s : ℕ} (he : 4 ≤ e)
    (hs : 0<s) (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : B.count=2) (him : ¬ B.HasRealEmbedding)
    (node : Fin B.size → ℝ) (hpos : ∀j,0<node j) (hnode : Function.Injective node)
    (hroots : ∀j,Hermite.hermiteValue ((node j:ℂ)*I) n=0)
    (f : ∀j : Fin B.size,HermiteDiskBranch n ((node j:ℂ)*I))
    (P : Fin B.size → Interpolation.WeightedJetPolynomial n (2*n^2))
    (c : ℤ) (hc₀ : c≠0)
    (hheight : ∀ k i j, |((P k).coefficient i j:ℝ)|≤
      Real.exp (80*(n:ℝ)^e*Real.log n))
    (hcancel : ∀ k j ℓ, ℓ<2*n^2 → Odd ℓ →
      iteratedDeriv ℓ ((P k).clearedOdd (f j).value) 0=0)
    (htarget : ∀ k j,
      iteratedDeriv (2*n^2+1) ((P k).clearedOdd (f j).value) 0 /
        ((2*n^2+1).factorial:ℂ)=(c:ℂ)*((node j:ℂ)*I)^(2*k.val+1)) :
    Real.log s<1000*(n:ℝ)^e*Real.log n := by
  have hn₂ : n=2*B.size := by
    have h := B.size_mul_count hf
    simpa only [hc,natDegree_H,Nat.mul_comm] using h.symm
  have hn : 4≤n := by have := B.size_ge_two; omega
  let v : ℝ := (Real.sqrt (s:ℝ))⁻¹
  have hsR : (0:ℝ)<s := by exact_mod_cast hs
  have hv : 0<v := inv_pos.mpr (Real.sqrt_pos.mpr hsR)
  have hvs : v^2*(s:ℝ)=1 := by
    dsimp [v]
    rw [inv_pow,Real.sq_sqrt hsR.le,inv_mul_cancel₀ hsR.ne']
  by_cases hvD : (v:ℂ) ∈ hermiteBranchDisk n
  · exact B.imaginary_block_height_of_polynomial_jets_on_disk_of_exponent he hs hf hc him
      node hpos hnode hroots f P c hc₀ hheight hcancel htarget hv hvs hvD
  · apply (log_parameter_lt_of_scale_outside_disk hn hsR hv hvs hvD).trans_le
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 he) (by norm_num))
      (Real.log_nonneg hn1)


end RootBlock
end Laguerre
