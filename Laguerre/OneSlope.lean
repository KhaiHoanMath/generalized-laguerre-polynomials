import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Newton polygon slopes via weighted Gauss norms

For integral monic factors, a Newton polygon consisting of one segment gives
a divisibility condition on the factor degrees, without choosing a splitting
field. The norm proof also works over an arbitrary integral domain with a
real-valued nonarchimedean absolute value.
-/

namespace Laguerre.Newton

open Polynomial

/-- Equality in a product of positive lower bounds forces equality in each factor. -/
private theorem left_eq_lower {a b A B : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (haA : a ≤ A)
    (hbB : b ≤ B) (eq : A*B = a*b) : A = a := by
  apply le_antisymm _ haA
  by_contra! h
  have := calc a*b < A*b := mul_lt_mul_of_pos_right h hb
               _ ≤ A*B := mul_le_mul_of_nonneg_left hbB hA
  linarith

/-- The one-segment case of the Newton polygon factor-degree argument.
If all nonleading coefficients have absolute value at most that of the
constant term, then every monic factor has its own constant and leading
coefficients on the same slope. -/
theorem constant_power_of_monic_factor {R : Type*} [CommRing R] [IsDomain R]
    (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v)
    {P f g : R[X]} (hf : f.Monic) (hg : g.Monic) (hfg : f*g = P)
    (hn : 0 < P.natDegree) (h0 : 0 < v (P.coeff 0))
    (h1 : v (P.coeff 0) ≤ 1)
    (hcoeff : ∀ k < P.natDegree, v (P.coeff k) ≤ v (P.coeff 0)) :
    v (f.coeff 0) ^ P.natDegree = v (P.coeff 0) ^ f.natDegree := by
  let c : ℝ := v (P.coeff 0) ^ (P.natDegree : ℝ)⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos h0 _
  have hc1 : c ≤ 1 := Real.rpow_le_one h0.le h1 (by positivity)
  have hcp : c ^ P.natDegree = v (P.coeff 0) :=
    Real.rpow_inv_natCast_pow h0.le hn.ne'
  have hm : P.Monic := hfg ▸ hf.mul hg
  have hgP : P.gaussNorm v c = c ^ P.natDegree := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm v c
      rw [hi]
      rcases lt_trichotomy i P.natDegree with h | h | h
      · rw [hcp]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le hc1) (v.nonneg _)).trans
          (by simpa using hcoeff i h)
      · simp [h, hm.coeff_natDegree]
      · simp [coeff_eq_zero_of_natDegree_lt h, hc.le]
    · simpa only [hm.coeff_natDegree, map_one, one_mul] using P.le_gaussNorm v hc.le P.natDegree
  have hdegrees : f.natDegree + g.natDegree = P.natDegree := hfg ▸ (hf.natDegree_mul hg).symm
  have hf_top := f.le_gaussNorm v hc.le f.natDegree
  have hg_top := g.le_gaussNorm v hc.le g.natDegree
  simp only [hf.coeff_natDegree, hg.coeff_natDegree, map_one, one_mul] at hf_top hg_top
  have hnorm : f.gaussNorm v c * g.gaussNorm v c = c ^ P.natDegree := by
    rw [← gaussNorm_mul hv hc, hfg, hgP]
  have hfN : f.gaussNorm v c = c ^ f.natDegree :=
    left_eq_lower (pow_pos hc _) (f.gaussNorm_nonneg v hc.le) hf_top hg_top
      (by rw [← pow_add, hdegrees, hnorm])
  have hf0 := f.le_gaussNorm v hc.le 0
  have hg0 := g.le_gaussNorm v hc.le 0
  simp only [pow_zero, mul_one] at hf0 hg0
  have hconst : v (f.coeff 0) * v (g.coeff 0) = v (P.coeff 0) := by
    simp only [← hfg, mul_coeff_zero, map_mul]
  have hg0pos : 0 < v (g.coeff 0) := by
    by_contra! h
    have hh := le_antisymm h (v.nonneg _)
    rw [hh, mul_zero] at hconst
    linarith
  have hfN' : f.gaussNorm v c = v (f.coeff 0) :=
    left_eq_lower hg0pos (f.gaussNorm_nonneg v hc.le) hf0 hg0 (by rw [hnorm,hcp,hconst])
  rw [← hfN', hfN, ← hcp, ← pow_mul, ← pow_mul, Nat.mul_comm]

noncomputable def integerPadic (p : ℕ) [Fact p.Prime] : AbsoluteValue ℤ ℝ where
  toFun z := (padicNorm p z : ℝ)
  map_mul' x y := by simp [padicNorm.mul]
  nonneg' x := by exact_mod_cast padicNorm.nonneg (p := p) (x : ℚ)
  eq_zero' z := by
    constructor
    · intro h
      exact_mod_cast padicNorm.zero_of_padicNorm_eq_zero (Rat.cast_eq_zero.mp h)
    · rintro rfl
      simp
  add_le' x y := by exact_mod_cast (padicNorm.triangle_ineq (p := p) (q := (x : ℚ)) (r := (y : ℚ)))

theorem integerPadic_nonarch (p : ℕ) [Fact p.Prime] :
    IsNonarchimedean (integerPadic p) := by
  intro x y
  change (padicNorm p ((x + y : ℤ) : ℚ) : ℝ) ≤ max (padicNorm p (x : ℚ) : ℝ) (padicNorm p (y : ℚ) : ℝ)
  exact_mod_cast (padicNorm.nonarchimedean (p := p) (q := (x : ℚ)) (r := (y : ℚ)))

theorem integerPadic_le_one (p : ℕ) [Fact p.Prime] (z : ℤ) :
    integerPadic p z ≤ 1 := by
  change (padicNorm p (z : ℚ) : ℝ) ≤ 1
  exact_mod_cast padicNorm.of_int (p := p) z

/-- Divisibility reverses the inequality between integral p-adic absolute values. -/
theorem integerPadic_le_of_dvd (p : ℕ) [Fact p.Prime] {a z : ℤ} (h : a ∣ z) :
    integerPadic p z ≤ integerPadic p a := by
  obtain ⟨t, rfl⟩ := h
  rw [map_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (integerPadic_le_one p t)
    ((integerPadic p).nonneg a)

/-- A common divisor of all lower coefficients, with exactly the constant
term's valuation, gives the denominator bound for every monic factor. -/
theorem factor_degree_dvd (n a p : ℕ) (hn : 0 < n) (hnonzero : a ≠ 0)
    [hp : Fact p.Prime] {P f g : ℤ[X]} (hdeg : P.natDegree = n)
    (heq : integerPadic p (P.coeff 0) = integerPadic p (a : ℤ))
    (hdiv : ∀ j < n, (a : ℤ) ∣ P.coeff j)
    (hf : f.Monic) (hg : g.Monic) (hfg : f*g = P) :
    n ∣ padicValNat p a * f.natDegree := by
  let v := integerPadic p
  have hzero : 0 < v (P.coeff 0) := by
    rw [show v = integerPadic p from rfl, heq]
    exact (integerPadic p).pos_iff.mpr (by exact_mod_cast hnonzero)
  have hcoeff (j) (hj : j < P.natDegree) : v (P.coeff j) ≤ v (P.coeff 0) := by
    rw [show v = integerPadic p from rfl, heq]
    exact integerPadic_le_of_dvd p (hdiv j (hdeg ▸ hj))
  have exp_eq := constant_power_of_monic_factor v (integerPadic_nonarch p) hf hg hfg
    (by rwa [hdeg]) hzero (integerPadic_le_one p _) hcoeff
  have hf0 : f.coeff 0 ≠ 0 := by
    intro hz
    have hz' : P.coeff 0 = 0 := by rw [← hfg, mul_coeff_zero, hz, zero_mul]
    rw [hz', map_zero] at hzero
    exact (lt_irrefl 0) hzero
  rw [hdeg, show v = integerPadic p from rfl, heq] at exp_eq
  change (padicNorm p (f.coeff 0 : ℚ) : ℝ)^n =
    (padicNorm p ((a : ℤ) : ℚ) : ℝ)^f.natDegree at exp_eq
  have hfn : (f.coeff 0 : ℚ) ≠ 0 := by exact_mod_cast hf0
  have hen : ((a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hnonzero
  rw [padicNorm.eq_zpow_of_nonzero hfn, padicNorm.eq_zpow_of_nonzero hen,
    Rat.cast_zpow, Rat.cast_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul] at exp_eq
  have heqexp := zpow_right_injective₀
    (show 0 < (((p : ℕ) : ℚ) : ℝ) by exact_mod_cast hp.out.pos)
    (show (((p : ℕ) : ℚ) : ℝ) ≠ 1 by exact_mod_cast hp.out.ne_one) exp_eq
  simp only [padicValRat.of_int, padicValInt.of_nat, neg_mul, neg_inj] at heqexp
  have hnat : padicValInt p (f.coeff 0) * n = padicValNat p a * f.natDegree := by
    exact_mod_cast heqexp
  exact ⟨padicValInt p (f.coeff 0), by rw [← hnat, Nat.mul_comm]⟩

/-- Simultaneous local degree divisibilities imply irreducibility over ℚ
when the degree and the local exponents have joint gcd one. -/
theorem irreducible_of_local_degrees {I : Type*} (S : Finset I) (e : I → ℕ)
    {P : ℤ[X]} {n : ℕ} (hn : 0 < n) (hm : P.Monic) (hdeg : P.natDegree = n)
    (hc : n.Coprime (S.gcd e))
    (hlocal : ∀ i ∈ S, ∀ f g : ℤ[X], f.Monic → g.Monic → f*g = P → n ∣ e i * f.natDegree) :
    Irreducible (P.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  apply hm.irreducible_iff_natDegree.mpr
  refine ⟨?_, ?_⟩
  · intro h
    have hd := hdeg
    rw [h, natDegree_one] at hd
    omega
  · intro f g hf hg hfg
    have hd : f.natDegree + g.natDegree = n := by
      rw [← hf.natDegree_mul hg, hfg, hdeg]
    have hmul : n ∣ S.gcd (fun p => e p * f.natDegree) := by
      apply Finset.dvd_gcd
      intro p hS
      exact hlocal p hS f g hf hg hfg
    rw [Finset.gcd_mul_right] at hmul
    have hdvd : n ∣ f.natDegree := hc.dvd_of_dvd_mul_left (by simpa using hmul)
    by_cases h : f.natDegree = 0
    · exact Or.inl h
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdvd
      exact Or.inr (by omega)

end Laguerre.Newton
