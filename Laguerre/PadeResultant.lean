import Laguerre.PadeTail
import Mathlib.NumberTheory.Padics.Complex
/-!
# A local bound for a Padé resultant

The product of the rootwise minima is at most both one and the product of
their second arguments. This produces the truncated contribution at one
prime directly from the constant term of the factor.
-/

namespace Laguerre

open Polynomial

private theorem product_of_minima_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 a * min 1 b ≤ min 1 (a*b) := by
  apply le_min
  · simpa using mul_le_mul (min_le_left 1 a) (min_le_left 1 b) (le_min zero_le_one hb) zero_le_one
  · exact mul_le_mul (min_le_right 1 a) (min_le_right 1 b) (le_min zero_le_one hb) ha

private theorem local_root_product {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : p.Prime) (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (hres : ∀ q : ℚ, v (algebraMap ℚ K q) = (padicNorm p q : ℝ)) (n r : ℕ)
    (t : Multiset K)
    (Hroot : ∀ x ∈ t, aeval x ((padeP n r).map (Int.castRingHom ℚ)) = 0) :
    v (t.map (fun x => aeval x ((padeQ n r).map (Int.castRingHom ℚ)))).prod ≤
      (v t.prod)^r * (min 1 ((padeRadiusInv p)^t.card * v t.prod))^(n+1) * ((r:ℝ)+1)^t.card := by
  let c := padeRadiusInv p
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have h₁ := pade_local_bound hp v hv hres n r a (Hroot a (Multiset.mem_cons_self _ _))
    have h₂ := ih (fun x hx => Hroot x (Multiset.mem_cons_of_mem hx))
    have h₁' : v (aeval a ((padeQ n r).map (Int.castRingHom ℚ))) ≤
        (v a)^r * (min 1 (c*v a))^(n+1) * ((r:ℝ)+1) := by
      apply h₁.trans
      exact mul_le_mul_of_nonneg_left (pade_digit_bound hp.one_lt r)
        (mul_nonneg (pow_nonneg (v.nonneg _) _) (pow_nonneg (le_min zero_le_one (mul_nonneg hc (v.nonneg _))) _))
    have hmin := product_of_minima_le (mul_nonneg hc (v.nonneg a))
      (mul_nonneg (pow_nonneg hc t.card) (v.nonneg t.prod))
    have hmin' : min 1 (c*v a) * min 1 (c^t.card * v t.prod) ≤ min 1 (c^(t.card+1)*(v a*v t.prod)) := by
      convert hmin using 2; ring
    have hpow := pow_le_pow_left₀ (mul_nonneg (le_min zero_le_one (mul_nonneg hc (v.nonneg _)))
      (le_min zero_le_one (mul_nonneg (pow_nonneg hc _) (v.nonneg _)))) hmin' (n+1)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Multiset.prod_cons, map_mul, Multiset.card_cons]
    apply (mul_le_mul h₁' h₂ (v.nonneg _) (by positivity)).trans
    change _ ≤ (v a*v t.prod)^r * (min 1 (c^(t.card+1)*(v a*v t.prod)))^(n+1) * ((r:ℝ)+1)^(t.card+1)
    calc
      _ = ((v a*v t.prod)^r * ((r:ℝ)+1)^(t.card+1)) *
          (min 1 (c*v a) * min 1 (c^t.card * v t.prod))^(n+1) := by
        rw [mul_pow, mul_pow, pow_succ ((r:ℝ)+1)]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)

private theorem reflect_eval_cast {K : Type*} [Field K] [CharZero K] (F : ℤ[X]) (x : K) :
    aeval x (F.map (Int.castRingHom ℚ)) = (F.map (Int.castRingHom K)).eval x := by
  rw [← eval_map_algebraMap, Polynomial.map_map]
  congr 2
  exact Subsingleton.elim _ _

/-- The local bound for every monic integral divisor of the reflected
polynomial, with the usual normalized rational p-adic absolute value. -/
theorem pade_resultant_at_prime {p : ℕ} (hp : p.Prime) (n r : ℕ) (F : ℤ[X])
    (hm : F.Monic) (hd : F ∣ padeP n r) :
    (padicNorm p (F.resultant (padeQ n r) : ℚ) : ℝ) ≤
      (padicNorm p ((F.coeff 0 : ℤ) : ℚ) : ℝ)^r *
      (min 1 ((padeRadiusInv p)^F.natDegree * (padicNorm p ((F.coeff 0 : ℤ) : ℚ) : ℝ)))^(n+1) *
      ((r:ℝ)+1)^F.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let K := PadicAlgCl p
  let v := IsAbsoluteValue.toAbsoluteValue (norm : K → ℝ)
  have hv : IsNonarchimedean v := PadicAlgCl.isNonarchimedean p
  have hres : ∀ q : ℚ, v (algebraMap ℚ K q) = (padicNorm p q : ℝ) := by
    intro q
    have he : (algebraMap ℚ_[p] K) (q : ℚ_[p]) = (algebraMap ℚ K q) := by simp
    rw [← he]
    exact (PadicAlgCl.norm_extends p _).trans (Padic.eq_padicNorm q)
  have hInt : ∀ z : ℤ, v (z : K) = (padicNorm p (z:ℚ) : ℝ) := by
    intro z
    simpa only [map_intCast] using hres z
  let φ := Int.castRingHom K
  let f := F.map φ
  let Q := (padeQ n r).map φ
  have hfm : f.Monic := hm.map _
  have hsp : f.Splits := IsAlgClosed.splits _
  have hnat : f.natDegree = F.natDegree := hm.natDegree_map _
  have hcard : f.roots.card = F.natDegree := hsp.natDegree_eq_card_roots.symm.trans hnat
  have hroot : ∀ x ∈ f.roots, aeval x ((padeP n r).map (Int.castRingHom ℚ)) = 0 := by
    intro x hx
    rw [reflect_eval_cast]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd φ hd)
      ((mem_roots hfm.ne_zero).mp hx)
  have h := local_root_product hp v hv hres n r f.roots hroot
  have hprod : v f.roots.prod = v (F.coeff 0 : K) := by
    have he := hsp.eval_eq_prod_roots_of_monic hfm 0
    have he' := congrArg v he
    rw [map_multiset_prod] at he'
    simpa [f, φ, ← coeff_zero_eq_eval_zero, map_multiset_prod, Multiset.map_map,
      Function.comp_def, AbsoluteValue.map_neg] using he'.symm
  have hR : (F.resultant (padeQ n r) : K) =
      (f.roots.map fun x => aeval x ((padeQ n r).map (Int.castRingHom ℚ))).prod := by
    have he := resultant_eq_prod_eval f Q (padeQ n r).natDegree natDegree_map_le hsp
    simp only [hfm.leadingCoeff, one_pow, one_mul, hnat] at he
    simpa only [f,Q,φ,resultant_map_map,Int.coe_castRingHom,reflect_eval_cast] using he
  simpa only [← hR,hprod,hInt,hcard] using h

end Laguerre
