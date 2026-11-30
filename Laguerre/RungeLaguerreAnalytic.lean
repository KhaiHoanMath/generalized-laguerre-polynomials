import Laguerre.RungeAnalyticLaurent
import Laguerre.RungeLaguerreInfinityAction

/-!
# Convergent Laurent expansions of actual generic field elements

The canonical splitting-field embedding lands in convergent Laurent
germs. The proof uses the actual analytic Hermite branches and closure
under field operations. Consequently every element of every fixed field
has an actual analytic numerator after a finite pole is cleared.
-/

noncomputable section
namespace Laguerre.RungeInfinity

open Polynomial RungeAnalytic
open scoped PowerSeries LaurentSeries

theorem single_one_mem_convergent (k : ℤ) :
    (HahnSeries.single k (1 : ℂ) : ℂ⸨X⸩) ∈ convergentLaurent := by
  have h := convergentLaurent.zpow_mem (taylor_mem AnalyticTaylor.identity) k
  simpa only [taylor_identity, ← RatFunc.single_zpow] using h

theorem constant_mem_convergent (c : ℂ) :
    (HahnSeries.single (0 : ℤ) c : ℂ⸨X⸩) ∈ convergentLaurent := by
  simpa only [taylor_constant] using taylor_mem (AnalyticTaylor.constant c)

theorem basePolynomialEmbedding_mem_convergent (P : ℚ[X]) :
    basePolynomialEmbedding P ∈ convergentLaurent := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [map_add] using convergentLaurent.add_mem hP hQ
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    apply convergentLaurent.mul_mem _ (convergentLaurent.pow_mem _ k)
    · change (inverseSquareSubstitution ℂ)
        (Polynomial.map (algebraMap ℚ ℂ) (Polynomial.C c)) ∈ _
      simp [inverseSquareSubstitution]
    · change (inverseSquareSubstitution ℂ)
        (Polynomial.map (algebraMap ℚ ℂ) Polynomial.X) ∈ _
      simpa using single_one_mem_convergent (-2)

theorem baseEmbedding_mem_convergent (x : Base) :
    baseEmbedding x ∈ convergentLaurent := by
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective ℚ[X] x
  rw [map_div₀, baseEmbedding_polynomial, baseEmbedding_polynomial]
  exact convergentLaurent.div_mem (basePolynomialEmbedding_mem_convergent P)
    (basePolynomialEmbedding_mem_convergent Q)

/-- The actual convergent Laurent germs form an intermediate field for
the inverse-square rational-parameter embedding. -/
def convergentIntermediateField : IntermediateField Base LaurentField :=
  { convergentLaurent with
    algebraMap_mem' := baseEmbedding_mem_convergent }

theorem laurentRoot_mem_convergent {n : ℕ} (hn : 0 < n) (z : Nodes n) :
    laurentRoot hn z ∈ convergentLaurent := by
  change hermiteLaurentRoot (branch hn z).formalSeries ∈ _
  unfold hermiteLaurentRoot
  apply convergentLaurent.sub_mem
    (convergentLaurent.mul_mem _ (single_one_mem_convergent (-1)))
    (single_one_mem_convergent (-2))
  exact taylor_mem ⟨(branch hn z).value,
    (branch hn z).analytic 0 (zero_mem_hermiteBranchDisk n)⟩

/-- Every element of the canonical generic splitting field has a
convergent expansion at the constructed actual infinity place. -/
theorem splittingEmbedding_mem_convergent {n : ℕ} (hn : 0 < n)
    (x : GenericField n) : splittingEmbedding hn x ∈ convergentLaurent := by
  let K := convergentIntermediateField.comap (splittingEmbedding hn)
  have htop : K.toSubalgebra = ⊤ := by
    apply top_unique
    rw [← Polynomial.SplittingField.adjoin_rootSet (genericLaguerrePolynomial ℚ n)]
    apply Algebra.adjoin_le
    intro r hr
    let z := (nodesEquivCanonicalRoots hn).symm ⟨r, hr⟩
    have hz : root hn z = r := congrArg Subtype.val
      ((nodesEquivCanonicalRoots hn).apply_symm_apply ⟨r, hr⟩)
    change splittingEmbedding hn r ∈ convergentLaurent
    rw [← hz, splittingEmbedding_root]
    exact laurentRoot_mem_convergent hn z
  have hx : x ∈ K.toSubalgebra := by rw [htop]; trivial
  exact hx

/-- Clearing a finite pole of any actual generic field element produces
the Taylor series of an actual analytic function. -/
theorem splittingEmbedding_analytic_numerator {n : ℕ} (hn : 0 < n)
    (x : GenericField n) :
    ∃ (m : ℕ) (f : analyticAtZero),
      splittingEmbedding hn x = HahnSeries.single (-(m : ℤ)) 1 * taylorHom f :=
  exists_analytic_numerator (splittingEmbedding_mem_convergent hn x)

end Laguerre.RungeInfinity
