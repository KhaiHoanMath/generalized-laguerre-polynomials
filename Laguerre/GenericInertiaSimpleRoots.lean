import Laguerre.InertiaBlocks

/-!
# Generic inertia fixes every root with nonzero reduction

In residue characteristic zero, the Laguerre recurrence makes every
nonzero residual root simple for every parameter. Consequently actual
inertia fixes each root outside the zero packet, provided it fixes the
parameter. No restriction to natural-number specializations is needed.
-/

noncomputable section
namespace Laguerre
open Polynomial

variable {R:Type*} [CommRing R]

/-- Simplicity of nonzero residual roots at every characteristic-zero
parameter prime. -/
theorem generic_laguerre_derivative_not_mem (I:Ideal R) [I.IsPrime]
    [CharZero (R⧸I)] {n:ℕ} {s x:R}
    (hx:(H n s).IsRoot x) (hunit:x∉I) :
    (derivative (H n s)).eval x∉I := by
  let π:=Ideal.Quotient.mk I
  have hr:(H n (π s)).IsRoot (π x):=by simpa only [map_H] using hx.map (f:=π)
  have hπx:π x≠0:=fun h=>hunit (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hd:=derivative_ne_zero_at_nonzero_root n (π s) hπx hr
  intro hmem
  apply hd
  have hz:π ((derivative (H n s)).eval x)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rwa [←Polynomial.eval_map_apply,←Polynomial.derivative_map,map_H] at hz

/-- Actual inertia fixes every root with nonzero reduction of a Laguerre
polynomial over a characteristic-zero residue field. -/
theorem generic_inertia_fixes_laguerre_unit_root [IsDomain R]
    {G:Type*} [Group G] [MulSemiringAction G R]
    (I:Ideal R) [I.IsPrime] [CharZero (R⧸I)] {n:ℕ} {s x:R}
    (hx:(H n s).IsRoot x) (hunit:x∉I) (g:G) (hg:g∈I.inertia G)
    (hs:g • s=s) : g • x=x := by
  have hgroot:(H n s).IsRoot (g • x):=by
    change (H n s).IsRoot ((MulSemiringAction.toRingHom G R g) x)
    have he:(MulSemiringAction.toRingHom G R g) s=s:=hs
    simpa only [map_H,he] using hx.map (f:=MulSemiringAction.toRingHom G R g)
  exact root_eq_of_sub_mem_of_derivative_not_mem I hx hgroot (hg x)
    (generic_laguerre_derivative_not_mem I hx hunit)

end Laguerre
