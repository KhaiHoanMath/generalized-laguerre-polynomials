import Laguerre.FiberBounds

/-! # The three exceptional centered traces -/
namespace Laguerre
open Polynomial UniqueFactorizationMonoid

/-- A quadratic-fiber evaluation within its trace interval has size at most n⁴. -/
theorem quadratic_fiber_size {n z : ℤ} (hn : 0<n) (hz : 0≤z) (hz' : z≤2*n) :
    |fiberAnnihilator n z 2| ≤ n^4 := by
  have hs : (z-n)^2 ≤ n^2 := by nlinarith [mul_nonneg hz (show 0≤2*n-z by omega)]
  have hn2 : n ≤ n^2 := by nlinarith [mul_nonneg hn.le (show 0≤n-1 by omega)]
  have ha : |z*(z-2*n)| ≤ n^2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (z-n)], by nlinarith [sq_nonneg n]⟩
  have hq : |(z-n)^2-n| ≤ n^2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (z-n)], by linarith⟩
  dsimp [fiberAnnihilator]
  rw [abs_mul, show n^4=n^2*n^2 by ring]
  exact mul_le_mul ha hq (abs_nonneg _) (sq_nonneg _)

/-- The first or second fiber divides the quadratic-fiber evaluation in
each of the three exceptional trace rows. -/
theorem exceptional_trace_rows (n d : ℤ) :
    fiberAnnihilator n (-d) 0 ∣ fiberAnnihilator n d 2 ∧
    fiberAnnihilator n d 1 ∣ fiberAnnihilator n (2*d) 2 ∧
    fiberAnnihilator n (n-d) 0 ∣ fiberAnnihilator n (n+d) 2 := by
  dsimp [fiberAnnihilator]
  refine ⟨⟨-((d-2*n)*((d-n)^2-n)),by ring⟩,
    ⟨4*((2*d-n)^2-n),by ring⟩, ⟨-(n+d)*(d^2-n),by ring⟩⟩

/-- Parameter pair when the shifted quadratic-fiber evaluation is nonzero.
The integer u is the normalized centered trace, and i is the first fiber used. -/
theorem quadratic_pair_bound {n a b i : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (hi : i ≤ 1)
    (hab : Nat.Coprime a b) {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ scaledH n (a:ℤ) b)
    (u : ℤ) (hA : scaledCenteredTrace f a = (b:ℤ)*u)
    (hz : 0 ≤ u+2*f.natDegree) (hz' : u+2*f.natDegree ≤ 2*(n:ℤ))
    (hdiv : fiberAnnihilator (n:ℤ) (u+(i:ℤ)*f.natDegree) i ∣
      fiberAnnihilator (n:ℤ) (u+2*f.natDegree) 2)
    (hne : fiberAnnihilator (n:ℤ) (u+2*f.natDegree) 2 ≠ 0) :
    radical ((a+i*b)*(a+2*b)) < b^3*n^6 := by
  have hle := bound_from_fiber_support (n:=n) (a:=a) (b:=b) (i:=i) (j:=2) (by omega)
    (by decide) (by omega) hn hab hf hd u _ hA hne (fun p _ h => by
      rcases h with h|h
      · exact h.trans hdiv
      · exact h)
  have hsize := quadratic_fiber_size (n:=(n:ℤ)) (by exact_mod_cast (show 0<n by omega)) hz hz'
  have hs : (fiberAnnihilator (n:ℤ) (u+2*f.natDegree) 2).natAbs ≤ n^4 := by
    apply (Nat.cast_le (α:=ℤ)).mp
    simpa [Int.natCast_natAbs] using hsize
  have hpow : n^4 < n^6 := Nat.pow_lt_pow_right (by omega) (by decide)
  exact (hle.trans hs).trans_lt (hpow.trans_le (Nat.le_mul_of_pos_left _ (pow_pos hb _)))

end Laguerre
