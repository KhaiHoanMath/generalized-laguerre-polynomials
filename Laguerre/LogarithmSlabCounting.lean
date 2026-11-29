import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Integer exponent sets in thin logarithmic slabs

Matveev, *An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers. II*, §10, selects many exponent
vectors in a weighted box intersected with a thin logarithmic slab. His
sharp volume estimate uses central sections and a shifted lattice.

For positive rational bases a finite pigeonhole argument supplies a useful
substitute with an exponential, rather than factorial, loss in the rank.
We subdivide a nonnegative integer box according to the logarithmic value,
choose a large fiber, and translate it by one of its points. The resulting
exponents are integral, contain zero, obey the centered coordinate bounds,
and have logarithmic value strictly smaller than the prescribed width.
No lower bound for a linear form is assumed or proved in this module.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- Exact finite-box version of the thin-slab selection. Translation is
injective, so the selected logarithmic fiber retains its entire cardinality. -/
theorem exists_nonnegative_integer_logarithm_slab_exact {ι : Type*} [Fintype ι]
    (a A : ι → ℝ) {L η : ℝ} (hL : 0<L) (hη : 0<η)
    (hA : ∀ i, 0<A i) (ha : ∀ i, 0≤a i) (haA : ∀ i, a i≤A i) :
    ∃ S : Finset (ι → ℤ), (0 : ι → ℤ)∈S ∧
      (∀ v∈S, ∀ i, |(v i:ℝ)|≤L/(2*A i)) ∧
      (∀ v∈S, |∑ i, (v i:ℝ)*a i|<L/η) ∧
      (∏ i, (⌊L/(2*A i)⌋₊+1)) ≤
        (⌊η*(Fintype.card ι:ℝ)/2⌋₊+1)*S.card := by
  let M : ι → ℕ := fun i => ⌊L/(2*A i)⌋₊
  let P := Fintype.piFinset (fun i => range (M i+1))
  let f : (ι → ℕ) → ℝ := fun m => ∑ i, (m i:ℝ)*a i
  let δ := L/η
  let B := ⌊η*(Fintype.card ι:ℝ)/2⌋₊+1
  let b : (ι → ℕ) → ℕ := fun m => ⌊f m/δ⌋₊
  have hδ : 0<δ := div_pos hL hη
  have hB : 0<B := by dsimp [B]; omega
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  have hcoord (m : ι → ℕ) (hm : m∈P) (i : ι) :
      (m i:ℝ)≤L/(2*A i) := by
    have hmM : m i≤M i := by
      have := mem_range.mp (Fintype.mem_piFinset.mp hm i)
      omega
    exact (by exact_mod_cast hmM : (m i:ℝ)≤M i).trans
      (Nat.floor_le (div_nonneg hL.le (mul_nonneg (by norm_num) (hA i).le)))
  have hf0 (m : ι → ℕ) : 0≤f m :=
    sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (ha i))
  have hfbound (m : ι → ℕ) (hm : m∈P) :
      f m≤(Fintype.card ι:ℝ)*L/2 := by
    have hp (i : ι) : (m i:ℝ)*a i≤L/2 := by
      have hmul := mul_le_mul (hcoord m hm i) (haA i) (ha i)
        (div_nonneg hL.le (mul_nonneg (by norm_num) (hA i).le))
      have heq : L/(2*A i)*A i=L/2 := by field_simp [(hA i).ne']
      rwa [heq] at hmul
    have hh := sum_le_sum (s:=univ) (fun i _ => hp i)
    simpa only [f,sum_const,card_univ,nsmul_eq_mul,mul_div_assoc] using hh
  have hbmap (m : ι → ℕ) (hm : m∈P) : b m∈range B := by
    apply mem_range.mpr
    have hr : f m/δ≤η*(Fintype.card ι:ℝ)/2 := by
      apply (div_le_iff₀ hδ).mpr
      have heq : η*(Fintype.card ι:ℝ)/2*δ=(Fintype.card ι:ℝ)*L/2 := by
        dsimp [δ]
        field_simp
      rw [heq]
      exact hfbound m hm
    have hfloor := Nat.floor_mono hr
    dsimp [b,B]
    omega
  have hP0 : (0 : ι → ℕ)∈P := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr (Nat.succ_pos _)
  have hPpos : (0:ℝ)<P.card := by exact_mod_cast card_pos.mpr ⟨0,hP0⟩
  have hmean : (range B).card • ((P.card:ℝ)/B)≤(P.card:ℝ) := by
    simp only [card_range,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hB'.ne']
  obtain ⟨j,hj,hcount⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (M:=ℝ) hbmap (nonempty_range_iff.mpr hB.ne') hmean
  let T := P.filter (fun m => b m=j)
  have hTpos : 0<T.card := by
    have hh : (0:ℝ)<T.card := (div_pos hPpos hB').trans_le hcount
    exact_mod_cast hh
  obtain ⟨m₀,hm₀⟩ := card_pos.mp hTpos
  let shift : (ι → ℕ) → (ι → ℤ) := fun m i => (m i:ℤ)-(m₀ i:ℤ)
  let S := T.image shift
  have hshift : Function.Injective shift := by
    intro m m' hh
    funext i
    have hi := congrFun hh i
    dsimp only [shift] at hi
    have hnat : (m i:ℤ)=(m' i:ℤ) := sub_left_inj.mp hi
    exact_mod_cast hnat
  have hScard : S.card=T.card := card_image_of_injective T hshift
  have hcount' : P.card≤B*S.card := by
    have hh := (div_le_iff₀ hB').mp hcount
    rw [mul_comm] at hh
    change (P.card:ℝ)≤(B:ℝ)*(T.card:ℝ) at hh
    rw [hScard]
    exact_mod_cast hh
  have hpoint (m : ι → ℕ) (hm : m∈T) :
      (j:ℝ)*δ≤f m ∧ f m<((j:ℝ)+1)*δ := by
    obtain ⟨hmP,hmj⟩ := mem_filter.mp hm
    have hlow := Nat.floor_le (div_nonneg (hf0 m) hδ.le)
    have hhigh := Nat.lt_floor_add_one (f m/δ)
    change b m=j at hmj
    change (b m:ℝ)≤f m/δ at hlow
    change f m/δ<(b m:ℝ)+1 at hhigh
    rw [hmj] at hlow hhigh
    exact ⟨(le_div_iff₀ hδ).mp hlow,(div_lt_iff₀ hδ).mp hhigh⟩
  refine ⟨S,?_,?_,?_,?_⟩
  · apply mem_image.mpr
    refine ⟨m₀,hm₀,?_⟩
    funext i
    simp [shift]
  · intro v hv i
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    have hmcoord := hcoord m (mem_filter.mp hm).1 i
    have h0coord := hcoord m₀ (mem_filter.mp hm₀).1 i
    have hmnonneg : (0:ℝ)≤m i := Nat.cast_nonneg _
    have h0nonneg : (0:ℝ)≤m₀ i := Nat.cast_nonneg _
    simp only [shift,Int.cast_sub,Int.cast_natCast]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro v hv
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    have hmval := hpoint m hm
    have h0val := hpoint m₀ hm₀
    have heq : (∑ i, (shift m i:ℝ)*a i)=f m-f m₀ := by
      simp only [shift,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib,f]
    rw [heq]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · have hPcard : P.card=∏ i, (M i+1) := by simp [P]
    simpa only [hPcard,M,B] using hcount'

/-- Arbitrary real logarithmic coordinates are allowed: reflecting each
coordinate according to its sign preserves the integer box and its cardinality. -/
theorem exists_integer_logarithm_slab_exact {ι : Type*} [Fintype ι]
    (a A : ι → ℝ) {L η : ℝ} (hL : 0<L) (hη : 0<η)
    (hA : ∀ i, 0<A i) (haA : ∀ i, |a i|≤A i) :
    ∃ S : Finset (ι → ℤ), (0 : ι → ℤ)∈S ∧
      (∀ v∈S, ∀ i, |(v i:ℝ)|≤L/(2*A i)) ∧
      (∀ v∈S, |∑ i, (v i:ℝ)*a i|<L/η) ∧
      (∏ i, (⌊L/(2*A i)⌋₊+1)) ≤
        (⌊η*(Fintype.card ι:ℝ)/2⌋₊+1)*S.card := by
  obtain ⟨T,hT0,hTb,hTs,hTc⟩ :=
    exists_nonnegative_integer_logarithm_slab_exact (fun i => |a i|) A
      hL hη hA (fun i => abs_nonneg _) haA
  let flip : (ι → ℤ) → (ι → ℤ) := fun v i => if a i<0 then -v i else v i
  have hflip (v : ι → ℤ) : flip (flip v)=v := by
    funext i
    dsimp [flip]
    split_ifs <;> simp
  have hinj : Function.Injective flip := by
    intro u v h
    simpa only [hflip] using congrArg flip h
  let S := T.image flip
  have hScard : S.card=T.card := card_image_of_injective T hinj
  refine ⟨S,?_,?_,?_,?_⟩
  · apply mem_image.mpr
    refine ⟨0,hT0,?_⟩
    funext i
    simp [flip]
  · intro v hv i
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have hh := hTb w hw i
    dsimp [flip]
    split_ifs <;> simpa using hh
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have heq : (∑ i, (flip w i:ℝ)*a i)=∑ i, (w i:ℝ)*|a i| := by
      apply sum_congr rfl
      intro i _
      dsimp [flip]
      split_ifs with h
      · rw [Int.cast_neg,abs_of_neg h]
        ring
      · rw [abs_of_nonneg (le_of_not_gt h)]
    rw [heq]
    exact hTs w hw
  · simpa only [hScard] using hTc

/-- A thin logarithmic slab contains at least exponentially many exponent
points at the natural height scale. The loss is `2^r(ηr/2+1)`, with no `r^r`
factor. The scaled inequality also covers rank zero and very short boxes. -/
theorem exists_integer_logarithm_slab {ι : Type*} [Fintype ι]
    (a A : ι → ℝ) {L η : ℝ} (hL : 0<L) (hη : 0<η)
    (hA : ∀ i, 0<A i) (haA : ∀ i, |a i|≤A i) :
    ∃ S : Finset (ι → ℤ), (0 : ι → ℤ)∈S ∧
      (∀ v∈S, ∀ i, |(v i:ℝ)|≤L/(2*A i)) ∧
      (∀ v∈S, |∑ i, (v i:ℝ)*a i|<L/η) ∧
      L^(Fintype.card ι)≤(2:ℝ)^(Fintype.card ι)*
        (η*(Fintype.card ι:ℝ)/2+1)*(∏ i, A i)*S.card := by
  obtain ⟨S,hS0,hSb,hSs,hSc⟩ :=
    exists_integer_logarithm_slab_exact a A hL hη hA haA
  refine ⟨S,hS0,hSb,hSs,?_⟩
  let r := Fintype.card ι
  let R := η*(r:ℝ)/2
  have hR : 0≤R := by dsimp [R]; positivity
  have hD : 0<(2:ℝ)^r*∏ i, A i :=
    mul_pos (by positivity) (prod_pos (fun i _ => hA i))
  have hprod : (∏ i, L/(2*A i))≤∏ i, ((⌊L/(2*A i)⌋₊+1:ℕ):ℝ) := by
    apply prod_le_prod
    · intro i _
      exact div_nonneg hL.le (mul_nonneg (by norm_num) (hA i).le)
    · intro i _
      simpa only [Nat.cast_add,Nat.cast_one] using
        (Nat.lt_floor_add_one (L/(2*A i))).le
  have heq : (∏ i, L/(2*A i))=L^r/((2:ℝ)^r*∏ i, A i) := by
    rw [prod_div_distrib,prod_mul_distrib]
    simp [r]
  rw [heq] at hprod
  have hcast : (∏ i, ((⌊L/(2*A i)⌋₊+1:ℕ):ℝ))≤
      ((⌊R⌋₊+1:ℕ):ℝ)*S.card := by
    exact_mod_cast hSc
  have hb : ((⌊R⌋₊+1:ℕ):ℝ)≤R+1 := by
    push_cast
    linarith [Nat.floor_le hR]
  have hbound := (hprod.trans hcast).trans
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg S.card))
  have hh := (div_le_iff₀ hD).mp hbound
  dsimp [R,r] at hh
  nlinarith

/-- The prime-base specialization requires no number-field lattice or
height machinery. The exponent set is a finite subset of the ordinary
integer lattice and all logarithmic coordinates are the actual prime logs. -/
theorem exists_prime_logarithm_slab {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) {L η : ℝ}
    (hL : 0<L) (hη : 0<η) :
    ∃ S : Finset (ι → ℤ), (0 : ι → ℤ)∈S ∧
      (∀ v∈S, ∀ i, |(v i:ℝ)|≤L/(2*Real.log (p i))) ∧
      (∀ v∈S, |∑ i, (v i:ℝ)*Real.log (p i)|<L/η) ∧
      L^(Fintype.card ι)≤(2:ℝ)^(Fintype.card ι)*
        (η*(Fintype.card ι:ℝ)/2+1)*(∏ i, Real.log (p i))*S.card := by
  have hlog (i : ι) : 0<Real.log (p i:ℝ) :=
    Real.log_pos (by exact_mod_cast (hp i).one_lt)
  exact exists_integer_logarithm_slab (fun i => Real.log (p i))
    (fun i => Real.log (p i)) hL hη hlog
    (fun i => le_of_eq (abs_of_pos (hlog i)))

/-- The weighted coordinate budget remains explicit even though the
archimedean logarithmic value is exponentially smaller. -/
theorem integer_slab_weighted_height_le {ι : Type*} [Fintype ι]
    (A : ι → ℝ) (v : ι → ℤ) {L : ℝ} (hA : ∀ i, 0<A i)
    (hv : ∀ i, |(v i:ℝ)|≤L/(2*A i)) :
    (∑ i, |(v i:ℝ)| * A i)≤(Fintype.card ι:ℝ)*L/2 := by
  have hpoint (i : ι) : |(v i:ℝ)| * A i≤L/2 := by
    have hh := mul_le_mul_of_nonneg_right (hv i) (hA i).le
    have heq : L/(2*A i)*A i=L/2 := by field_simp [(hA i).ne']
    rwa [heq] at hh
  have hh := sum_le_sum (s:=univ) (fun i _ => hpoint i)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_div_assoc] using hh

/-- A particularly simple exponential choice of slab width. The lattice
cardinality loss is at most `4^r(r+1)`, while the logarithmic value is less
than `L/2^r`. This is the rank dependence needed by a weak Matveev route. -/
theorem exists_exponential_logarithm_slab {ι : Type*} [Fintype ι]
    (a A : ι → ℝ) {L : ℝ} (hL : 0<L)
    (hA : ∀ i, 0<A i) (haA : ∀ i, |a i|≤A i) :
    ∃ S : Finset (ι → ℤ), (0 : ι → ℤ)∈S ∧
      (∀ v∈S, ∀ i, |(v i:ℝ)|≤L/(2*A i)) ∧
      (∀ v∈S, |∑ i, (v i:ℝ)*a i|<L/(2:ℝ)^(Fintype.card ι)) ∧
      L^(Fintype.card ι)≤(4:ℝ)^(Fintype.card ι)*
        ((Fintype.card ι:ℝ)+1)*(∏ i, A i)*S.card := by
  obtain ⟨S,hS0,hSb,hSs,hSc⟩ := exists_integer_logarithm_slab a A
    (η:=(2:ℝ)^(Fintype.card ι)) hL (by positivity) hA haA
  refine ⟨S,hS0,hSb,hSs,?_⟩
  let r := Fintype.card ι
  have hQ : (1:ℝ)≤(2:ℝ)^r := one_le_pow₀ (by norm_num)
  have hQ4 : (4:ℝ)^r=((2:ℝ)^r)^2 := by rw [←pow_mul,show r*2=2*r by omega,pow_mul]; norm_num
  have hc : (2:ℝ)^r*((2:ℝ)^r*(r:ℝ)/2+1)≤(4:ℝ)^r*((r:ℝ)+1) := by
    rw [hQ4]
    have hnn := mul_nonneg (sq_nonneg ((2:ℝ)^r)) (Nat.cast_nonneg r : (0:ℝ)≤r)
    nlinarith
  have hmass : 0≤(∏ i, A i)*(S.card:ℝ) :=
    mul_nonneg (prod_nonneg (fun i _ => (hA i).le)) (Nat.cast_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hc hmass
  change L^r≤(4:ℝ)^r*((r:ℝ)+1)*(∏ i, A i)*S.card
  change L^r≤(2:ℝ)^r*((2:ℝ)^r*(r:ℝ)/2+1)*(∏ i, A i)*S.card at hSc
  exact hSc.trans (by simpa only [mul_assoc] using hh)

/-- The exponential base of the slab width is freely selectable. Taking a
larger fixed base enlarges the analytic interpolation radius while retaining
an exponential support-cardinality cost. -/
theorem exists_base_logarithm_slab {ι : Type*} [Fintype ι]
    (b : ℝ) (hb : 1≤b) (a A : ι → ℝ) {L : ℝ} (hL : 0<L)
    (hA : ∀ i, 0<A i) (haA : ∀ i, |a i|≤A i) :
    ∃ S : Finset (ι → ℤ), (0 : ι → ℤ)∈S ∧
      (∀ v∈S, ∀ i, |(v i:ℝ)|≤L/(2*A i)) ∧
      (∀ v∈S, |∑ i, (v i:ℝ)*a i|<L/b^(Fintype.card ι)) ∧
      L^(Fintype.card ι)≤(2*b)^(Fintype.card ι)*
        ((Fintype.card ι:ℝ)+1)*(∏ i, A i)*S.card := by
  obtain ⟨S,hS0,hSb,hSs,hSc⟩ := exists_integer_logarithm_slab a A
    (η:=b^(Fintype.card ι)) hL (pow_pos (lt_of_lt_of_le zero_lt_one hb) _) hA haA
  refine ⟨S,hS0,hSb,hSs,?_⟩
  let r := Fintype.card ι
  have hB : 1≤b^r := one_le_pow₀ hb
  have hc : (2:ℝ)^r*(b^r*(r:ℝ)/2+1)≤(2*b)^r*((r:ℝ)+1) := by
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hr : (0:ℝ)≤r := Nat.cast_nonneg _
    have hnn := mul_nonneg (le_trans zero_le_one hB) hr
    nlinarith
  have hmass : 0≤(∏ i, A i)*(S.card:ℝ) :=
    mul_nonneg (prod_nonneg (fun i _ => (hA i).le)) (Nat.cast_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hc hmass
  change L^r≤(2*b)^r*((r:ℝ)+1)*(∏ i, A i)*S.card
  change L^r≤(2:ℝ)^r*(b^r*(r:ℝ)/2+1)*(∏ i, A i)*S.card at hSc
  exact hSc.trans (by simpa only [mul_assoc] using hh)

end Laguerre
