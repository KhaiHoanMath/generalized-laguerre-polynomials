import Laguerre.RootBlockEnergy
import Laguerre.NewtonIndex
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Prime divisibility of actual block occupations

The product of the roots in a block belongs to the block field, whose degree
is the number of blocks. After embedding the splitting field in a p-adic
algebraic closure, the norm of this product records its occupation of a
Newton packet. Comparing the slope denominator with the local minimal
polynomial proves prime divisibility of each occupation whenever that prime
exceeds the number of blocks. This argument needs no inertia generator.
-/

noncomputable section
namespace Laguerre

open Polynomial Finset MulAction Energy Adelic
open scoped Classical Pointwise

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ
attribute [local instance] RootBlock.blockIndexDecidableEq

namespace Newton

/-- The denominator of the norm of an algebraic p-adic number divides
its local degree. The numerator need not be coprime to the denominator. -/
theorem padic_norm_denominator_degree {p : ℕ} [hp : Fact p.Prime]
    {x : PadicAlgCl p} {w e : ℕ} (hw : 0 < w)
    (habs : ‖x‖^w = (p:ℝ)^(-(e:ℤ))) :
    w ∣ e * (minpoly ℚ_[p] x).natDegree := by
  let f := minpoly ℚ_[p] x
  let d := f.natDegree
  let b := f.coeff 0
  have hi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero,zero_pow hw.ne'] at habs
    exact (zpow_pos (by exact_mod_cast hp.out.pos) _).ne' habs.symm
  have hb : b ≠ 0 := minpoly.coeff_zero_ne_zero hi hx0
  have hd : d ≠ 0 := (minpoly.natDegree_pos hi).ne'
  have eqnorm : ‖x‖ = ‖b‖^(1/(d:ℝ)) :=
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] (PadicAlgCl p) x
  have hpow : ‖x‖^d = (p:ℝ)^(-b.valuation) := by
    rw [eqnorm,one_div,Real.rpow_inv_natCast_pow (norm_nonneg _) hd,
      Padic.norm_eq_zpow_neg_valuation hb]
  have heq : ((p:ℝ)^(-(e:ℤ)))^d = ((p:ℝ)^(-b.valuation))^w := by
    rw [←habs,←hpow,←pow_mul,←pow_mul,Nat.mul_comm w d]
  have exp_eq : (-(e:ℤ))*(d:ℤ) = -b.valuation*(w:ℤ) := by
    apply (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt : 1 < (p:ℝ))).injective
    simpa only [zpow_mul,zpow_natCast] using heq
  exact Int.natCast_dvd_natCast.mp ⟨b.valuation,by
    push_cast
    linear_combination -exp_eq⟩

/-- A prime larger than the rational degree cannot be absorbed by the
local degree in the norm-denominator relation. -/
theorem prime_dvd_norm_numerator {p P w e a : ℕ} [Fact p.Prime]
    {x : PadicAlgCl p} (hx : IsIntegral ℚ x)
    (hdegree : (minpoly ℚ x).natDegree ≤ a)
    (hw : 0 < w) (habs : ‖x‖^w = (p:ℝ)^(-(e:ℤ)))
    (hP : P.Prime) (hPa : a < P) (hPw : P ∣ w) : P ∣ e := by
  let d := (minpoly ℚ_[p] x).natDegree
  have hdpos : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
  have hdle : d ≤ a := by
    have hdiv := minpoly.dvd_map_of_isScalarTower ℚ ℚ_[p] x
    have he : ((minpoly ℚ x).map (algebraMap ℚ ℚ_[p])).natDegree =
        (minpoly ℚ x).natDegree := natDegree_map _
    exact (natDegree_le_of_dvd hdiv (map_ne_zero (minpoly.ne_zero hx))).trans
      (he.trans_le hdegree)
  obtain he | hd := hP.dvd_mul.mp (hPw.trans (padic_norm_denominator_degree hw habs))
  · exact he
  · exact False.elim ((hPa.trans_le (Nat.le_of_dvd hdpos hd)).not_ge hdle)

end Newton

namespace RootBlock

variable {f : ℚ[X]} (B : RootBlock f)

/-- The original block as an index in its invariant partition. -/
def originalIndex : B.BlockIndex := ⟨B.carrier,mem_orbit_self _⟩

/-- The product of a translated block's roots in the actual splitting field. -/
def splittingBlockProduct (hf : Irreducible f) (C : B.BlockIndex) : f.SplittingField :=
  ∏ x ∈ partitionFiber (B.splittingLabel hf) C, x.val

/-- Block products are permuted by the same action as the blocks. -/
theorem splittingBlockProduct_equivariant (hf : Irreducible f) (g : f.Gal)
    (C : B.BlockIndex) :
    g (B.splittingBlockProduct hf C) = B.splittingBlockProduct hf (g • C) := by
  rw [splittingBlockProduct,map_prod]
  apply Finset.prod_bij (fun x _ => permuteRoots f g x)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [B.splittingLabel_equivariant hf g x,(Finset.mem_filter.mp hx).2]
  · intro x _ y _ hxy
    exact (permuteRoots f g).injective hxy
  · intro y hy
    refine ⟨(permuteRoots f g).symm y,?_,(permuteRoots f g).apply_symm_apply y⟩
    refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
    apply (MulAction.injective g)
    exact (B.splittingLabel_equivariant hf g _).symm.trans
      ((congrArg (B.splittingLabel hf) ((permuteRoots f g).apply_symm_apply y)).trans
        (Finset.mem_filter.mp hy).2)
  · intro x _
    rfl

/-- The original block product lies in the stabilizer's fixed field. -/
theorem splittingBlockProduct_mem_blockField (hf : Irreducible f) :
    B.splittingBlockProduct hf B.originalIndex ∈ B.blockField := by
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro g hg
  have he : (show f.Gal from g) • B.originalIndex = B.originalIndex :=
    Subtype.ext (MulAction.mem_stabilizer_iff.mp hg)
  exact (B.splittingBlockProduct_equivariant hf (show f.Gal from g) B.originalIndex).trans
    (congrArg (B.splittingBlockProduct hf) he)

/-- A block product has rational degree at most the number of blocks. -/
theorem splittingBlockProduct_degree_le (hf : Irreducible f) (C : B.BlockIndex) :
    (minpoly ℚ (B.splittingBlockProduct hf C)).natDegree ≤ B.count := by
  let y : B.blockField :=
    ⟨B.splittingBlockProduct hf B.originalIndex,B.splittingBlockProduct_mem_blockField hf⟩
  have hbase : (minpoly ℚ (B.splittingBlockProduct hf B.originalIndex)).natDegree ≤
      B.count := by
    change (minpoly ℚ (B.blockField.val y)).natDegree ≤ B.count
    rw [minpoly.algHom_eq _ B.blockField.val.injective]
    exact (minpoly.natDegree_le y).trans_eq (B.finrank_blockField hf.separable)
  obtain ⟨g,hg⟩ := C.property
  have he : g • B.originalIndex = C := Subtype.ext hg
  rw [←he,←B.splittingBlockProduct_equivariant]
  exact (congrArg Polynomial.natDegree
    (minpoly.algEquiv_eq (show f.SplittingField ≃ₐ[ℚ] f.SplittingField from g) _)).trans_le hbase

/-- The block product's norm is exactly the common packet norm raised to
the number of packet roots in that block. -/
theorem splittingBlockProduct_packet_norm (hf : Irreducible f)
    (v : PrimeNorms f.SplittingField) (p : Nat.Primes) {r : ℝ} (hr : r < 1)
    (hroots : ∀ x : f.rootSet f.SplittingField, v.norm p x.val = r ∨ v.norm p x.val = 1)
    (C : B.BlockIndex) :
    v.norm p (B.splittingBlockProduct hf C) =
      r^((partitionFiber (B.splittingLabel hf) C).filter fun x => v.norm p x.val < 1).card := by
  rw [splittingBlockProduct,map_prod]
  have he (x : f.rootSet f.SplittingField) :
      v.norm p x.val = if v.norm p x.val < 1 then r else 1 := by
    obtain hx | hx := hroots x
    · simp [hx,hr]
    · simp [hx]
  calc
    _ = ∏ x ∈ partitionFiber (B.splittingLabel hf) C,
        if v.norm p x.val < 1 then r else 1 := Finset.prod_congr rfl (fun x _ => he x)
    _ = _ := by rw [←Finset.prod_filter]; simp

/-- Prime occupation divisibility for the actual Laguerre Galois blocks.
Only the node, its valuation numerator, and the block count occur as hypotheses. -/
theorem prime_dvd_nodePacket_occupation {n s j : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (p : Nat.Primes) (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) {P : ℕ} (hP : P.Prime) (hPa : B.count < P)
    (hPw : P ∣ n-j) (hPe : ¬P ∣ (s+j).factorization p.val) (C : B.BlockIndex) :
    P ∣ partitionOccupation (B.splittingLabel hf)
      (nodePacket (PrimeNorms.canonical (H n (s:ℚ)).SplittingField) p n s) C := by
  let E := (H n (s:ℚ)).SplittingField
  let v := PrimeNorms.canonical E
  let : Fact p.val.Prime := ⟨p.property⟩
  let φ : E →ₐ[ℚ] PadicAlgCl p.val := IsAlgClosed.lift
  let x := B.splittingBlockProduct hf C
  let k := partitionOccupation (B.splittingLabel hf) (nodePacket v p n s) C
  let e := (s+j).factorization p.val
  have hsplit : (H n (s:E)).Splits := by
    simpa only [map_H,map_natCast] using SplittingField.splits (H n (s:ℚ))
  obtain ⟨r,hr0,hr1,hrpow,hroots,_,_⟩ := node_root_packets v p hnp hs hj hnode hsplit
  have hroot (z : (H n (s:ℚ)).rootSet E) : v.norm p z.val = r ∨ v.norm p z.val = 1 := by
    apply hroots z.val
    have hz := z.property
    simpa only [rootSet_def,Finset.mem_coe,Multiset.mem_toFinset,aroots_def,map_H,map_natCast] using hz
  have hk : ((partitionFiber (B.splittingLabel hf) C).filter
      fun z => v.norm p z.val < 1).card = k := by
    congr 1
    ext z
    simp only [Finset.mem_filter,mem_partitionFiber,mem_nodePacket]
    exact and_comm
  have hn : ‖φ x‖ = r^k := by
    change v.norm p x = _
    rw [B.splittingBlockProduct_packet_norm hf v p hr1 hroot C,hk]
  have hnorm : ‖φ x‖^(n-j) = (p.val:ℝ)^(-((e*k:ℕ):ℤ)) := by
    rw [hn,←pow_mul,Nat.mul_comm k (n-j),pow_mul,hrpow]
    rw [←zpow_natCast,←zpow_mul]
    congr 1
    push_cast
    ring
  have hx : IsIntegral ℚ (φ x) := (Algebra.IsIntegral.isIntegral x).map φ
  have hdegree : (minpoly ℚ (φ x)).natDegree ≤ B.count := by
    rw [minpoly.algHom_eq φ φ.injective]
    exact B.splittingBlockProduct_degree_le hf C
  have hdiv : P ∣ e*k := Newton.prime_dvd_norm_numerator hx hdegree
    (Nat.sub_pos_of_lt hj) hnorm hP hPa hPw
  exact (hP.dvd_mul.mp hdiv).resolve_left hPe

/-- The height ratio supplies the needed nondivisibility of the valuation
numerator, uniformly for every large prime dividing the chosen node. -/
theorem prime_dvd_nodePacket_occupation_of_height {n s j : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (p : Nat.Primes) (hn : 1 < n) (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) {P : ℕ} (hP : P.Prime) (hPa : B.count < P)
    (hPw : P ∣ n-j) (hheight : Real.log ((s:ℝ)+n)/Real.log n ≤ P)
    (C : B.BlockIndex) :
    P ∣ partitionOccupation (B.splittingLabel hf)
      (nodePacket (PrimeNorms.canonical (H n (s:ℚ)).SplittingField) p n s) C := by
  apply B.prime_dvd_nodePacket_occupation hf p hnp hs hj hnode hP hPa hPw ?_ C
  have hepos := p.property.factorization_pos_of_dvd (show s+j ≠ 0 by omega) hnode
  have he : (s+j).factorization p.val < P := by
    exact_mod_cast (large_prime_exponent_lt hn hs hj hnp).trans_le hheight
  intro hdiv
  exact (Nat.le_of_dvd hepos hdiv).not_gt he

/-- The sharp remainder lower bound for the projector mass of an actual
Newton packet. Its occupation divisibility is proved from block products. -/
theorem nodePacket_mass_lower_bound {n s j : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (p : Nat.Primes) (hnp : n < p.val) (hs : 0 < s) (hj : j < n)
    (hnode : p.val ∣ s+j) {P : ℕ} (hP : P.Prime) (hPa : B.count < P)
    (hPw : P ∣ n-j) (hPe : ¬P ∣ (s+j).factorization p.val) :
    let r := ((n-j)/P)%B.count
    (P:ℝ)^2*r*((B.count:ℝ)-r)/(n:ℝ) ≤
      blockMass (B.energyMatrix hf)
        (nodePacket (PrimeNorms.canonical (H n (s:ℚ)).SplittingField) p n s) := by
  let E := (H n (s:ℚ)).SplittingField
  let v := PrimeNorms.canonical E
  have hb : 0 < B.size := by have := B.size_ge_two; omega
  have hsplit : (H n (s:E)).Splits := by
    simpa only [map_H,map_natCast] using SplittingField.splits (H n (s:ℚ))
  have hcard : Fintype.card ((H n (s:ℚ)).rootSet (H n (s:ℚ)).SplittingField) = n := by
    convert! Polynomial.card_rootSet_eq_natDegree hf.separable
      (SplittingField.splits (H n (s:ℚ))) using 1
    exact (natDegree_H _ _).symm
  have hdiv (C : B.BlockIndex) :=
    B.prime_dvd_nodePacket_occupation hf p hnp hs hj hnode hP hPa hPw hPe C
  have h := blockProjector_imbalance_of_dvd (B.splittingLabel hf) hb
    (B.splittingLabel_fiber_card hf) (nodePacket v p n s) hP.pos hdiv
  simpa only [nodePacket_card v p hnp hs hj hnode hsplit,card_blockIndex,hcard,
    energyMatrix] using h

/-- The sum of the sharp prime-packet lower bounds is bounded by the
global block energy. This is the arithmetic energy inequality with all
Galois blocks, local occupations, and finite places constructed. -/
theorem laguerre_prime_packet_energy_bound {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hf : Irreducible (H n (s:ℚ)))
    (B : RootBlock (H n (s:ℚ))) (T : Finset Nat.Primes) (j P : Nat.Primes → ℕ)
    (hTn : ∀ p ∈ T, n < p.val) (hTj : ∀ p ∈ T, j p < n)
    (hnode : ∀ p ∈ T, p.val ∣ s+j p) (hP : ∀ p ∈ T, (P p).Prime)
    (hPa : ∀ p ∈ T, B.count < P p) (hPw : ∀ p ∈ T, P p ∣ n-j p)
    (hPe : ∀ p ∈ T, ¬P p ∣ (s+j p).factorization p.val) :
    (∑ p ∈ T, (((s+j p).factorization p.val:ℝ)/(n-j p:ℕ)) *
      ((P p:ℝ)^2*((((n-j p)/P p)%B.count:ℕ):ℝ)*
        ((B.count:ℝ)-((((n-j p)/P p)%B.count:ℕ):ℝ))/(n:ℝ)) * Real.log p.val) ≤
      ((B.count:ℝ)-1) *
        ((1/2:ℝ)*Real.log s + (31/20:ℝ)*Real.log n + Real.log 40) := by
  let E := (H n (s:ℚ)).SplittingField
  let v := PrimeNorms.canonical E
  have hs0 : 0 < s := by omega
  have hb : 0 < B.size := by have := B.size_ge_two; omega
  have hsplit : (H n (s:E)).Splits := by
    simpa only [map_H,map_natCast] using SplittingField.splits (H n (s:ℚ))
  have hcard : Fintype.card ((H n (s:ℚ)).rootSet E) = n := by
    have hsplit' : ((H n (s:ℚ)).map (algebraMap ℚ E)).Splits := by
      simpa only [map_H,map_natCast] using hsplit
    simpa only [natDegree_H] using Polynomial.card_rootSet_eq_natDegree hf.separable hsplit'
  apply le_trans _ (B.laguerre_packet_energy_bound hn hs hu hf T j hTn hTj hnode)
  apply Finset.sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast p.property.one_lt.le))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := B.nodePacket_mass_lower_bound hf p (hTn p hp) hs0 (hTj p hp)
    (hnode p hp) (hP p hp) (hPa p hp) (hPw p hp) (hPe p hp)
  rw [energyMatrix,blockProjector_blockMass (B.splittingLabel hf) hb
    (B.splittingLabel_fiber_card hf),
    nodePacket_card v p (hTn p hp) hs0 (hTj p hp) (hnode p hp) hsplit,hcard] at h
  exact h

/-- The coefficient of the rough-node logarithm supplied by a prime
divisor of the packet width. -/
def primePacketWeight (n a N P : ℕ) : ℝ :=
  (P:ℝ)^2*(((N/P)%a:ℕ):ℝ)*((a:ℝ)-(((N/P)%a:ℕ):ℝ))/((n:ℝ)*N)

/-- The prime-width block inequality, summed over all large prime factors
of any chosen set of nodes. The height hypothesis disposes of valuation
numerators, and disjointness of the node prime supports is proved internally. -/
theorem prime_width_roughNodeLog_bound {n s : ℕ} (hn : 2 ≤ n) (hs : n ≤ s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hf : Irreducible (H n (s:ℚ)))
    (B : RootBlock (H n (s:ℚ))) (J : Finset ℕ) (hJ : J ⊆ range n)
    (P : ℕ → ℕ) (hP : ∀ j ∈ J, (P j).Prime)
    (hPa : ∀ j ∈ J, B.count < P j) (hPw : ∀ j ∈ J, P j ∣ n-j)
    (hheight : ∀ j ∈ J, Real.log ((s:ℝ)+n)/Real.log n ≤ P j) :
    (∑ j ∈ J, primePacketWeight n B.count (n-j) (P j) * roughNodeLog n (s+j)) ≤
      ((B.count:ℝ)-1) *
        ((1/2:ℝ)*Real.log s + (31/20:ℝ)*Real.log n + Real.log 40) := by
  let E := (H n (s:ℚ)).SplittingField
  let v := PrimeNorms.canonical E
  let F := weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) (B.energyMatrix hf)
  have hs0 : 0 < s := by omega
  have hsplit : (H n (s:E)).Splits := by
    simpa only [map_H,map_natCast] using SplittingField.splits (H n (s:ℚ))
  obtain ⟨hF,S,_,hout,hupper⟩ := B.laguerre_energy_budget hn hs hu hf
  have hlocal (j : ℕ) (hj : j ∈ J) (p : ℕ)
      (hp : p ∈ (s+j).primeFactors.filter (n < ·)) :
      primePacketWeight n B.count (n-j) (P j) *
        ((s+j).factorization p:ℝ)*Real.log p ≤ F p := by
    obtain ⟨hpf,hnp⟩ := mem_filter.mp hp
    let q : Nat.Primes := ⟨p,Nat.prime_of_mem_primeFactors hpf⟩
    have hjn : j < n := mem_range.mp (hJ hj)
    have hnode : p ∣ s+j := Nat.dvd_of_mem_primeFactors hpf
    have hepos := q.property.factorization_pos_of_dvd (show s+j ≠ 0 by omega) hnode
    have he : (s+j).factorization p < P j := by
      exact_mod_cast (large_prime_exponent_lt (by omega) hs0 hjn hnp).trans_le (hheight j hj)
    have hPe : ¬P j ∣ (s+j).factorization p :=
      fun h => (Nat.le_of_dvd hepos h).not_gt he
    have hm := B.nodePacket_mass_lower_bound hf q hnp hs0 hjn hnode
      (hP j hj) (hPa j hj) (hPw j hj) hPe
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm
        (show 0 ≤ ((s+j).factorization p:ℝ)/(n-j:ℕ) by positivity))
      (Real.log_nonneg (by exact_mod_cast q.property.one_le : (1:ℝ) ≤ p))
    change _ ≤ weightedEnergy v (H n (s:ℚ)) (laguerreCorrection n) (B.energyMatrix hf) p
    rw [node_packet_weightedEnergy v q hnp hs0 hjn hnode hsplit]
    apply le_trans _ hmul
    apply le_of_eq
    dsimp only [primePacketWeight]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  calc
    _ = ∑ j ∈ J, ∑ p ∈ (s+j).primeFactors.filter (n < ·),
        primePacketWeight n B.count (n-j) (P j) *
          ((s+j).factorization p:ℝ)*Real.log p := by
      simp only [roughNodeLog,mul_sum,mul_assoc]
    _ ≤ ∑ j ∈ J, ∑ p ∈ (s+j).primeFactors.filter (n < ·), F p :=
      sum_le_sum (fun j hj => sum_le_sum (fun p hp => hlocal j hj p hp))
    _ ≤ ∑ j ∈ range n, ∑ p ∈ (s+j).primeFactors.filter (n < ·), F p :=
      sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => sum_nonneg (fun p _ => hF p))
    _ ≤ ∑ p ∈ S, F p := node_prime_sum_le n s F hF S hout
    _ ≤ _ := hupper

end RootBlock
end Laguerre
