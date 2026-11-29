import Laguerre.SlabAuxiliaryDerivatives

/-!
# Pure torus auxiliary polynomials on prime logarithmic slabs

The ordinary variable is absent, so its positive-order derivative rows are
identically zero. Counting only the genuine Euler equations saves one
complete multi-index coordinate. The primitive integer Siegel construction
therefore uses exactly `(2*X+1) * choose(T+r-1,r-1)` equations while retaining
the full existing mixed-derivative vanishing interface.
-/

noncomputable section
namespace Laguerre.Slab
open Finset Real
open scoped Classical

/-- Bounded Euler multi-indices, with no ordinary-variable coordinate. -/
abbrev EulerMultiIndex (q T : ℕ) :=
  {t : Fin q → Fin (T+1) // ∑ j,(t j : ℕ)≤T}

/-- Reinterpret bounded Euler indices as natural tuples of bounded total order. -/
def eulerMultiIndexEquiv (q T : ℕ) : EulerMultiIndex q T ≃
    {t : Fin q → ℕ // ∑ j,t j≤T} where
  toFun t := ⟨fun j => (t.1 j : ℕ),t.2⟩
  invFun t := ⟨fun j => ⟨t.1 j,by
    have hj : t.1 j≤∑ i,t.1 i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    omega⟩,t.2⟩
  left_inv t := by apply Subtype.ext; funext j; apply Fin.ext; rfl
  right_inv t := by apply Subtype.ext; rfl

/-- Omitting the identically zero ordinary derivatives saves one complete
variable in the stars-and-bars equation count. -/
theorem card_eulerMultiIndex (q T : ℕ) :
    Fintype.card (EulerMultiIndex q T)=(T+q).choose q := by
  cases q with
  | zero =>
      let : Unique (EulerMultiIndex 0 T) := {
        default := ⟨fun j => Fin.elim0 j,by simp⟩
        uniq := fun t => Subsingleton.elim _ _ }
      simp
  | succ q =>
      let e : EulerMultiIndex (q+1) T ≃ Work.BW.MultIdx (q+1) T :=
        (eulerMultiIndexEquiv (q+1) T).trans (Work.BW.multIdxConsEquiv q T).symm
      rw [Fintype.card_congr e,Work.BW.card_multIdx _ _ (by omega)]

abbrev TorusEqnIdx (r X T : ℕ) :=
  {s : ℤ // s∈Finset.Icc (-(X : ℤ)) X} × EulerMultiIndex (r-1) T

/-- Embed each genuine torus equation as a mixed equation of ordinary order zero. -/
def torusEquationToMixed {r X T : ℕ} (e : TorusEqnIdx r X T) :
    Work.BW.AuxEqnIdx r X T :=
  ⟨e.1,⟨(0,fun j => (e.2.1 j : ℕ)),by simpa only [zero_add] using e.2.2⟩⟩

theorem card_torus_equations (r X T : ℕ) :
    Fintype.card (TorusEqnIdx r X T)=
      (2*X+1)*(T+(r-1)).choose (r-1) := by
  rw [Fintype.card_prod,card_eulerMultiIndex,Fintype.card_coe,Int.card_Icc]
  have hh : ((X : ℤ)+1-(-(X : ℤ))).toNat=2*X+1 := by omega
  rw [hh]

theorem derivativeRow_zero_of_ordinary_order_pos {r X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p : Fin r → ℕ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ)
    (e : Work.BW.AuxEqnIdx r X T) (he : 0<e.2.1.1)
    (lm : CoefficientIndex 0 S) : derivativeRow p γ e lm=0 := by
  have hu : (lm.1 : ℕ)=0 := by have hh := lm.1.isLt; omega
  have hf : (lm.1 : ℕ).descFactorial e.2.1.1=0 := Nat.descFactorial_of_lt (by omega)
  simp only [derivativeRow,derivativeMoment,hf,Nat.cast_zero,zero_mul,Int.cast_zero]

/-- For a pure torus polynomial, vanishing of all Euler equations already
implies every mixed equation in the existing analytic interface. -/
theorem mixed_kernel_of_torus_kernel {r X T : ℕ} {S : Finset (Fin r → ℤ)}
    (p : Fin r → ℕ) (γ : Fin (r-1) → (Fin r → ℤ) → ℤ)
    (z : CoefficientIndex 0 S → ℤ)
    (hker : ∀ e : TorusEqnIdx r X T,
      ∑ lm,derivativeRow p γ (torusEquationToMixed e) lm*(z lm : ℚ)=0) :
    ∀ e : Work.BW.AuxEqnIdx r X T,
      ∑ lm,derivativeRow p γ e lm*(z lm : ℚ)=0 := by
  intro e
  by_cases he : e.2.1.1=0
  · have hsum : (∑ j,e.2.1.2 j)≤T := by have hh := e.2.2; omega
    let u : Fin (r-1) → Fin (T+1) := fun j => ⟨e.2.1.2 j,by
      have hj : e.2.1.2 j≤∑ i,e.2.1.2 i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      omega⟩
    let e' : TorusEqnIdx r X T := ⟨e.1,⟨u,hsum⟩⟩
    have heq : torusEquationToMixed e'=e := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact Prod.ext he.symm rfl
    simpa only [heq] using hker e'
  · apply Finset.sum_eq_zero
    intro lm _
    rw [derivativeRow_zero_of_ordinary_order_pos p γ e (by omega) lm,zero_mul]

/-- Primitive integer coefficients for a pure torus slab polynomial. The
row count is exactly the count in `r-1` Euler directions, while the output
satisfies the full mixed-derivative interface with additive degree zero. -/
theorem exists_integer_torus_slab_kernel {r X T : ℕ}
    (S : Finset (Fin r → ℤ)) (hS0 : (0 : Fin r → ℤ)∈S)
    (p M : Fin r → ℕ) (hp : ∀ i,0<p i)
    (hS : ∀ v∈S,∀ i,|v i|≤(M i : ℤ))
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) {G U E : ℝ}
    (hG : 1≤G) (hU0 : 0≤U) (hE0 : 0≤E)
    (hγ : ∀ v∈S,∀ j,|(γ j v : ℝ)|≤G)
    (hU : (∑ i,(M i : ℝ)*Real.log (p i))≤U)
    (hE : ∀ v∈S,|∑ i,(v i : ℝ)*Real.log (p i)|≤E)
    (hcard : 2*((2*X+1)*(T+(r-1)).choose (r-1))≤S.card) :
    ∃ z : CoefficientIndex 0 S → ℤ,z≠0 ∧ univ.gcd z=1 ∧
      (∀ e : Work.BW.AuxEqnIdx r X T,
        ∑ lm,derivativeRow p γ e lm*(z lm : ℚ)=0) ∧
      (∀ lm,|(z lm : ℝ)|≤Real.exp
        (rowHeightBudget 0 X T G U E+Real.log S.card)) := by
  have hpos : 0<Fintype.card (CoefficientIndex 0 S) := by
    simpa only [card_coefficients,zero_add,one_mul] using card_pos.mpr ⟨0,hS0⟩
  have hhalf : 2*Fintype.card (TorusEqnIdx r X T)≤Fintype.card (CoefficientIndex 0 S) := by
    simpa only [card_torus_equations,card_coefficients,zero_add,one_mul] using hcard
  obtain ⟨z,hz,hprim,hvan,hbound⟩ := Laguerre.exists_primitive_integer_kernel_bound_of_half_card
    hpos hhalf (fun e : TorusEqnIdx r X T => derivativeRow p γ (torusEquationToMixed e))
    (rowHeightBudget_nonneg 0 X T hG hU0 hE0)
    (fun e => logHeight_derivativeRow_le p M hp hS γ hG (by simpa only [Nat.cast_zero] using (zero_le_one.trans hG)) hU0 hE0 hγ hU hE
      (torusEquationToMixed e))
  refine ⟨z,hz,hprim,mixed_kernel_of_torus_kernel p γ z hvan,?_⟩
  simpa only [card_coefficients,zero_add,one_mul] using hbound

/-- The actual prime logarithmic slab supports a pure torus auxiliary
polynomial with the reduced equation count. All ordinary positive-order
conditions in the mixed interface are automatic. -/
theorem exists_prime_torus_slab_auxiliary_base {r X T : ℕ}
    (b : ℝ) (hb : 1≤b) (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) {L G : ℝ}
    (hL : 0<L) (hG : 1≤G)
    (hγ : ∀ v : Fin r → ℤ,
      (∀ i,|(v i : ℝ)|≤L/(2*Real.log (p i))) →
      ∀ j,|(γ j v : ℝ)|≤G)
    (hcard : (2 : ℝ)*(2*(X : ℝ)+1)*((T+(r-1)).choose (r-1) : ℝ)*
      (2*b)^r*((r : ℝ)+1)*(∏ i,Real.log (p i))≤L^r) :
    ∃ S : Finset (Fin r → ℤ),(0 : Fin r → ℤ)∈S ∧
      (∀ v∈S,∀ i,|(v i : ℝ)|≤L/(2*Real.log (p i))) ∧
      (∀ v∈S,|∑ i,(v i : ℝ)*Real.log (p i)|<L/b^r) ∧
      L^r≤(2*b)^r*((r : ℝ)+1)*(∏ i,Real.log (p i))*S.card ∧
      ∃ z : CoefficientIndex 0 S → ℤ,z≠0 ∧ univ.gcd z=1 ∧
        (∀ e : Work.BW.AuxEqnIdx r X T,
          ∑ lm,derivativeRow p γ e lm*(z lm : ℚ)=0) ∧
        (∀ lm,|(z lm : ℝ)|≤Real.exp
          (rowHeightBudget 0 X T G ((r : ℝ)*L/2) (L/b^r)+Real.log S.card)) := by
  have hb0 : 0<b := zero_lt_one.trans_le hb
  have hlog (i : Fin r) : 0<Real.log (p i) :=
    Real.log_pos (by exact_mod_cast (hp i).one_lt)
  obtain ⟨S,hS0,hSb,hSs,hSc⟩ := Laguerre.exists_base_logarithm_slab b hb
    (fun i => Real.log (p i)) (fun i => Real.log (p i)) hL hlog
    (fun i => (abs_of_pos (hlog i)).le)
  simp only [Fintype.card_fin] at hSs hSc
  refine ⟨S,hS0,hSb,hSs,hSc,?_⟩
  let M : Fin r → ℕ := fun i => ⌊L/(2*Real.log (p i))⌋₊
  have hS (v : Fin r → ℤ) (hv : v∈S) (i : Fin r) : |v i|≤(M i : ℤ) :=
    integer_abs_le_nat_floor (v i) (hSb v hv i)
  let C : ℝ := (2*b)^r*((r : ℝ)+1)*(∏ i,Real.log (p i))
  have hC : 0<C := mul_pos (mul_pos (by positivity) (by positivity))
    (prod_pos (fun i _ => hlog i))
  have hcount : 2*((2*X+1)*(T+(r-1)).choose (r-1))≤S.card := by
    have hbound : ((2*((2*X+1)*(T+(r-1)).choose (r-1)) : ℕ) : ℝ)*C≤(S.card : ℝ)*C := by
      calc
        _ ≤ L^r := by
          simpa only [C,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,mul_assoc] using hcard
        _ ≤ C*S.card := hSc
        _ = _ := by ring
    have hh := (mul_le_mul_iff_left₀ hC).mp (by simpa only [mul_comm C] using hbound)
    exact_mod_cast hh
  exact exists_integer_torus_slab_kernel S hS0 p M (fun i => (hp i).pos) hS γ hG
    (by positivity) (by positivity) (fun v hv => hγ v (hSb v hv))
    (prime_radius_logarithmic_budget p hp hL) (fun v hv => (hSs v hv).le) hcount

end Laguerre.Slab
