import Laguerre.SquareRootParameterIrreducibility
import Laguerre.ArithmeticRankObstructions

/-!
# Both arithmetic conclusions in the square-root parameter range

The new irreducibility interval lies inside the independently proved
Baker–Wüstholz primitive window. Thus it gives both conclusions of
Theorem 1.1 without an analytic hypothesis. Negative discriminant gives
the full symmetric action in degrees two and three modulo four.

The remaining counterexample descriptions retain their actual prime-rank
and imaginary-block data, with the reducible window starting at the
stronger square-root boundary.
-/

noncomputable section
namespace Laguerre
open Polynomial UniqueFactorizationMonoid
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The exact square-root cutoff lies in the proved primitive window. -/
theorem log_parameter_le_degree_sqrt_of_square_root_cutoff {n s : ℕ}
    (hn : 2≤n) (hs : 0<s)
    (hheight : 4915200*(Real.log ((s:ℝ)+n)/Real.log n)^2≤n) :
    Real.log (s:ℝ)≤(n:ℝ)*Real.sqrt n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hn1 : (1:ℝ)<n := by exact_mod_cast hn
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hu : 0<Real.log (n:ℝ) := Real.log_pos hn1
  let A := Real.log ((s:ℝ)+n)/Real.log n
  have hA : 0<A := div_pos (Real.log_pos (by linarith)) hu
  have hsqrt : (Real.sqrt (n:ℝ))^2=n := Real.sq_sqrt hn'.le
  have hAroot : A≤Real.sqrt n := by
    change 4915200*A^2≤n at hheight
    nlinarith [sq_nonneg A,Real.sqrt_nonneg (n:ℝ)]
  have hlog : Real.log (n:ℝ)≤n := by
    linarith [Real.log_le_sub_one_of_pos hn']
  have hmul := mul_le_mul hAroot hlog hu.le (Real.sqrt_nonneg (n:ℝ))
  have hLA : Real.log ((s:ℝ)+n)=A*Real.log n := by
    dsimp [A]
    field_simp
  have hL := Real.log_le_log hs'
    (show (s:ℝ)≤(s:ℝ)+n from le_add_of_nonneg_right (Nat.cast_nonneg n))
  rw [hLA] at hL
  simpa only [mul_comm] using hL.trans hmul

/-- Both conclusions hold at the exact closed normalized square-root
cutoff, with a single threshold uniform in the positive parameter. -/
theorem exists_square_root_height_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      4915200*(Real.log ((s:ℝ)+n)/Real.log n)^2≤n →
      Irreducible (H n (s:ℚ)) ∧ ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨Ni,hi⟩ := exists_square_root_height_irreducible
  obtain ⟨Ng,hg⟩ := exists_containsAlternating_of_log_le_degree_sqrt
  refine ⟨max 2 (max Ni Ng),?_⟩
  intro n s hn hs hheight
  have hf := hi n s (by omega) hs hheight
  exact ⟨hf,hg n s (by omega) hs hf
    (log_parameter_le_degree_sqrt_of_square_root_cutoff (by omega) hs hheight)⟩

/-- Both conclusions throughout the simpler parameter interval
`log s ≤ sqrt n · log n / 5000`. -/
theorem exists_square_root_parameter_arithmetic :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Real.log (s:ℝ)≤Real.sqrt n*Real.log n/5000 →
      Irreducible (H n (s:ℚ)) ∧ ContainsAlternating (H n (s:ℚ)) := by
  obtain ⟨N,hN⟩ := exists_square_root_height_arithmetic
  refine ⟨max N (10000^2),?_⟩
  intro n s hn hs hheight
  exact hN n s (by omega) hs
    (square_root_cutoff_of_parameter_height (by omega) hs hheight)

/-- Full symmetric action at the exact square-root cutoff in the two
negative-discriminant degree classes. -/
theorem exists_square_root_height_symmetric :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      (n%4=2 ∨ n%4=3) →
      4915200*(Real.log ((s:ℝ)+n)/Real.log n)^2≤n →
      Irreducible (H n (s:ℚ)) ∧
        (Gal.galActionHom (H n (s:ℚ)) ℂ).range=⊤ := by
  obtain ⟨N,hN⟩ := exists_square_root_height_arithmetic
  refine ⟨N,?_⟩
  intro n s hn hs hmod hheight
  obtain ⟨hi,ha⟩ := hN n s hn hs hheight
  exact ⟨hi,galois_image_eq_top_of_mod_four hs hmod ha⟩

/-- Full symmetric action throughout the parameter-only square-root
interval in degrees two and three modulo four. -/
theorem exists_square_root_parameter_symmetric :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      (n%4=2 ∨ n%4=3) →
      Real.log (s:ℝ)≤Real.sqrt n*Real.log n/5000 →
      Irreducible (H n (s:ℚ)) ∧
        (Gal.galActionHom (H n (s:ℚ)) ℂ).range=⊤ := by
  obtain ⟨N,hN⟩ := exists_square_root_parameter_arithmetic
  refine ⟨N,?_⟩
  intro n s hn hs hmod hheight
  obtain ⟨hi,ha⟩ := hN n s hn hs hheight
  exact ⟨hi,galois_image_eq_top_of_mod_four hs hmod ha⟩

/-- Any remaining reducible specialization lies strictly between the
square-root lower boundary and the elementary upper height cap. -/
theorem exists_reducible_square_root_window :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      ¬Irreducible (H n (s:ℚ)) →
      Real.sqrt n*Real.log n/5000<Real.log s ∧
        Real.log s<2*(n:ℝ)*Real.log n := by
  obtain ⟨N,hN⟩ := exists_square_root_parameter_irreducible
  refine ⟨max 2 N,?_⟩
  intro n s hn hs hr
  refine ⟨?_,(reducible_parameter_cap (by omega) hs hr).2⟩
  by_contra! hsmall
  exact hr (hN n s (by omega) hs hsmall)

/-- The sharpened actual counterexample alternatives preserve the growing
small-prime obstruction and the imaginary quadratic quotient independence. -/
theorem exists_square_root_arithmetic_rank_obstructions :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      ¬(Irreducible (H n (s:ℚ)) ∧ ContainsAlternating (H n (s:ℚ))) →
      (((Real.sqrt n*Real.log n/5000<Real.log s ∧
          Real.log s<2*(n:ℝ)*Real.log n) ∧
        ¬Irreducible (H n (s:ℚ))) ∧
        ∃ i j : ℕ, i<j ∧ j≤3 ∧ radical ((s+i)*(s+j))<n^6 ∧
          (((s+i)*(s+j)).primeFactors.filter (n≤·)).card≤5 ∧
          (let q := (((s+i)*(s+j)).primeFactors.filter (·<n)).card
           Real.log n<4096*((q:ℝ)+7)*Real.log ((q:ℝ)+7))) ∨
      (Irreducible (H n (s:ℚ)) ∧
        ∃ B : RootBlock (H n (s:ℚ)), B.count=2 ∧ ¬B.HasRealEmbedding ∧
          bakerWustholzLogCutoff n<Real.log s ∧
          Real.log s<1000*(n:ℝ)^6*Real.log n ∧
          ∃ W : NearbyBlockWitness n s,
            LinearIndependent ℚ (fun i : Fin 9 =>
              W.weightedPowerData.smallLogSpan.mkQ
                (Real.log (W.weightedPowerData.largeLogBase i)))) := by
  obtain ⟨No,ho⟩ := exists_arithmetic_counterexample_rank_obstructions
  obtain ⟨Nr,hr⟩ := exists_reducible_square_root_window
  refine ⟨max No Nr,?_⟩
  intro n s hn hs hbad
  rcases ho n s (by omega) hs hbad with ⟨hred,hprimes⟩ | hblock
  · exact Or.inl ⟨⟨hr n s (by omega) hs hred.2,hred.2⟩,hprimes⟩
  · exact Or.inr hblock

end Laguerre
