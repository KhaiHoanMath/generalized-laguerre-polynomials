import Laguerre.FourFiberTheorem
import Laguerre.LogarithmicForms

/-!
# The large-parameter range

The four-fiber theorem and the scalar prime-logarithm estimate imply
Corollary 2.16 for every positive exponent, uniformly in denominators
bounded by a fixed power of the degree.
-/

namespace Laguerre
open Real Polynomial UniqueFactorizationMonoid

private theorem eventually_rpow_exceeds {t M : ℝ} (ht : 0<t) (hM : 0<M) :
    ∃ N : ℕ, 2≤N ∧ ∀ n : ℕ, N≤n → M<(n:ℝ)^t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (exp (log M/t))
  refine ⟨max 2 k, le_max_left _ _, ?_⟩
  intro n hn
  have hn2 : 2≤n := (le_max_left _ _).trans hn
  have hkn : k≤n := (le_max_right _ _).trans hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hcut := (Real.lt_log_iff_exp_lt hn').mpr (hk.trans_le (by exact_mod_cast hkn))
  have h := (div_lt_iff₀ ht).mp hcut
  rw [Real.rpow_def_of_pos hn']
  exact (Real.log_lt_iff_lt_exp hM).mp h

/-- The polynomial-denominator large-parameter argument uses only a
uniform subpolynomial height bound for nearby integers. This interface
allows different proved scalar estimates and absolute constants. -/
theorem rational_large_parameter_of_nearby_height
    (hHeight : ∀ η : ℝ,0<η → ∃ D : ℝ,1≤D ∧ ∀ x h : ℕ,0<x → 0<h →
      log x≤2*log h+2+D*((radical (x*(x+h)) : ℕ) : ℝ)^(2*η))
    {A ε : ℝ} (hA : 0≤A) (hε : 0<ε) :
    ∃ N : ℕ, 2≤N ∧ ∀ n a b : ℕ, N≤n → 0<a → 0<b → a.Coprime b →
      (b:ℝ)≤(n:ℝ)^A → (n:ℝ)^ε≤log a → Irreducible (scaledH n (a:ℚ) b) := by
  let d := 3*A+6
  let t := ε/2
  let η := t/(2*d)
  have hd : 0<d := by dsimp [d]; linarith
  have ht : 0<t := by dsimp [t]; positivity
  have hη : 0<η := div_pos ht (by positivity)
  have hdη : d*(2*η)=t := by dsimp [η]; field_simp
  have htt : t+t=ε := by dsimp [t]; ring
  obtain ⟨D,hD,hheight⟩ := hHeight η hη
  let M := 10+2*A/t+D
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨N,hN,hcut⟩ := eventually_rpow_exceeds ht hM
  refine ⟨N,hN,?_⟩
  intro n a b hn ha hb hab hden hlarge
  have hn2 := hN.trans hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  let Z := (n:ℝ)^t
  have hZ : 1 ≤ Z := Real.one_le_rpow hn1 ht.le
  have hZpos : 0 < Z := by linarith
  have hZbig : M < Z := hcut n hn
  have hZ2 : (n:ℝ)^ε = Z*Z := by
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
  have hblog' : log h ≤ 2+A*log n := by linarith
  have hr : ((radical (x*(a+j*b)):ℕ):ℝ) ≤ (n:ℝ)^d := by
    have hcast : ((radical (x*(a+j*b)):ℕ):ℝ) ≤ (b:ℝ)^3*(n:ℝ)^6 := by
      exact_mod_cast hrad.le
    calc
      _ ≤ (b:ℝ)^3*(n:ℝ)^6 := hcast
      _ ≤ ((n:ℝ)^A)^3*(n:ℝ)^6 := by gcongr
      _ = _ := by
        dsimp only [d]
        rw [Real.rpow_add hn', mul_comm 3 A, ← Real.rpow_mul_natCast hn'.le A 3]
        norm_num
  have hradpow := Real.rpow_le_rpow (by positivity) hr (show 0≤2*η by positivity)
  rw [← Real.rpow_mul hn'.le, hdη] at hradpow
  have hdprod := mul_le_mul_of_nonneg_left hradpow (show 0≤D by linarith)
  change D*_ ≤ D*Z at hdprod
  have hln : log n ≤ Z/t := Real.log_le_rpow_div hn'.le ht
  have hlogh : 2*log h ≤ 4+(2*A/t)*Z := by
    have hscaled := mul_le_mul_of_nonneg_left hln hA
    calc 2*log h ≤ 4+2*(A*(Z/t)) := by linarith
         _ = _ := by ring
  have hbnd : log a ≤ M*Z := by
    dsimp only [M]
    linarith
  have hcontra : log a < Z*Z := hbnd.trans_lt (mul_lt_mul_of_pos_right hZbig hZpos)
  exact hcontra.not_ge (hZ2 ▸ hlarge)

/-- The polynomial-denominator large-parameter conclusion of Corollary 2.16
from the original numerical Matveev input. -/
theorem rational_large_parameter_of_matveev (hMat : MatveevPrimeEstimate)
    {A ε : ℝ} (hA : 0≤A) (hε : 0<ε) :
    ∃ N : ℕ, 2≤N ∧ ∀ n a b : ℕ, N≤n → 0<a → 0<b → a.Coprime b →
      (b:ℝ)≤(n:ℝ)^A → (n:ℝ)^ε≤log a → Irreducible (scaledH n (a:ℚ) b) :=
  rational_large_parameter_of_nearby_height (fun _ hη=>nearby_height_of_matveev hMat hη) hA hε

/-- The height input used in the uniform irreducibility proof, simultaneously
for all positive integral specializations and for every exponent. -/
theorem reducible_height_of_matveev (hMat : MatveevPrimeEstimate) {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s → ¬Irreducible (H n (s:ℚ)) → log s < (n:ℝ)^ε := by
  obtain ⟨N,_,hh⟩ := rational_large_parameter_of_matveev hMat (A:=0) le_rfl hε
  refine ⟨N,?_⟩
  intro n s hn hs hred
  by_contra! hbig
  have hi := hh n s 1 hn hs (by decide) (by simp) (by simp) hbig
  have he : scaledH n (s:ℚ) 1=H n (s:ℚ) := by simpa using scaledH_mul n (s:ℚ) 1
  exact hred (by simpa [he] using hi)

end Laguerre
