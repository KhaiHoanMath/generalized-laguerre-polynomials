import Laguerre.FareyOccupation

/-!
# Packet energy at a prescribed rational density

For an exact reduced density `a/b`, deleting widths divisible by `b`
gives the sharper gap `1/(b A)`, where `A = log(s+n)/log n` bounds
the valuation exponents. The general Farey argument only uses a gap
of order `1/A^2`. This file retains the actual denominator throughout
the node deletion and energy calculation.
-/

namespace Laguerre
open Finset Real

/-- The integral cross-determinant gives the exact denominator product. -/
theorem fraction_separation_product {a b c d : ℕ}
    (hb : 0 < b) (hd : 0 < d)
    (hne : (a : ℝ)/b ≠ (c : ℝ)/d) :
    1/((b : ℝ)*d) ≤ |(a : ℝ)/b-(c : ℝ)/d| := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdet : (a : ℤ)*d-(b : ℤ)*c ≠ 0 := by
    intro h
    apply hne
    apply (div_eq_div_iff hb'.ne' hd'.ne').mpr
    rw [mul_comm (c : ℝ)]
    exact_mod_cast sub_eq_zero.mp h
  have hdet' : 1 ≤ |(a : ℝ)*d-b*c| := by
    exact_mod_cast Int.one_le_abs hdet
  rw [div_sub_div _ _ hb'.ne' hd'.ne', abs_div,
    abs_of_pos (mul_pos hb' hd')]
  exact div_le_div_of_nonneg_right hdet' (mul_pos hb' hd').le

/-- At a width not divisible by the reduced density denominator, every
admissible occupation is separated by `1/(b A)`. No bound on `b` is needed. -/
theorem excluded_width_rational_density_gap {N k e a b : ℕ} {A : ℝ}
    (hN : 0 < N) (he : 0 < e) (hke : N ∣ k*e)
    (heA : (e : ℝ) ≤ A) (hb : 0 < b) (hab : a.Coprime b)
    (hwidth : ¬ b ∣ N) :
    1/((b : ℝ)*A) ≤ |(k : ℝ)/N-(a : ℝ)/b| := by
  obtain ⟨c,d,hd,_,hde,hred⟩ := reduced_packet_occupation hN he hke
  have hne : (a : ℝ)/b ≠ (c : ℝ)/d := by
    intro h
    rw [← hred] at h
    have hcross : a*N = k*b := by
      exact_mod_cast (div_eq_div_iff
        (by exact_mod_cast hb.ne') (by exact_mod_cast hN.ne')).mp h
    exact hwidth (hab.symm.dvd_of_dvd_mul_left
      (show b ∣ a*N by rw [hcross]; exact dvd_mul_left _ _))
  have hdA : (d : ℝ) ≤ A :=
    (show (d : ℝ) ≤ e by exact_mod_cast hde).trans heA
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    _ ≤ 1/((b : ℝ)*d) := one_div_le_one_div_of_le
      (mul_pos hb' hd') (mul_le_mul_of_nonneg_left hdA hb'.le)
    _ ≤ |(a : ℝ)/b-(c : ℝ)/d| := fraction_separation_product hb hd hne
    _ = _ := by rw [← hred, abs_sub_comm]

/-- Many nodes retain positive rough logarithmic mass and the exact-density
gap after maximal-valuation deletion. -/
theorem exists_rational_density_rough_nodes {n s a b : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hb : 2 ≤ b) (hab : a.Coprime b)
    (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s) :
    let A := Real.log ((s : ℝ)+n)/Real.log n
    ∃ J : Finset ℕ, J ⊆ range n ∧
      (n : ℝ)/50*Real.log s < ∑ j ∈ J, roughNodeLog n (s+j) ∧
      ∀ j ∈ J, (n : ℝ)/8 ≤ (n-j : ℕ) ∧
        ∀ k e : ℕ, 0 < e → (e : ℝ) ≤ A → n-j ∣ k*e →
          1/((b : ℝ)*A) ≤ |(k : ℝ)/(n-j : ℕ)-(a : ℝ)/b| := by
  obtain ⟨I,hI,hcard,hgap⟩ := exists_many_excluded_widths n b hb
  obtain ⟨J,hJI,hdel,hdiv⟩ := exists_smooth_node_deletion I n.primesLE hI
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hprime := prime_count_lt_hundredth hn hu
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnlarge : (400 : ℝ) ≤ n := by
    have hlog := Real.log_le_sub_one_of_pos hn'
    linarith
  have hcardJ : (21/50 : ℝ)*n < J.card := by
    have hdel' : (I.card : ℝ) ≤ J.card+n.primesLE.card := by exact_mod_cast hdel
    linarith
  refine ⟨J,hJI.trans hI,rough_node_log_mass hn hs hu hbig J hcardJ hdiv,?_⟩
  intro j hj
  obtain ⟨hwidth,hnot⟩ := hgap j (hJI hj)
  refine ⟨hwidth,?_⟩
  intro k e he heA hke
  have hjn := mem_range.mp (hI (hJI hj))
  exact excluded_width_rational_density_gap (by omega) he hke heA
    (by omega) hab hnot

/-- The global packet sum at density `a/b` has an exact-denominator lower bound. -/
theorem rational_density_packet_energy_lower {n s a b : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hb : 2 ≤ b) (hab : a.Coprime b)
    (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s) (k : ℕ → ℕ → ℕ)
    (hocc : ∀ j < n, ∀ p ∈ (s+j).primeFactors, n < p →
      n-j ∣ k j p*(s+j).factorization p) :
    let A := Real.log ((s : ℝ)+n)/Real.log n
    (n : ℝ)^2*(1/((b : ℝ)*A))^2/400*Real.log s <
      packetEnergySum n s ((a : ℝ)/b) k := by
  let A := Real.log ((s : ℝ)+n)/Real.log n
  let η := 1/((b : ℝ)*A)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : 1 < n := by
    have hlog := Real.log_pos_iff hn'.le
    exact_mod_cast hlog.mp (show 0 < Real.log (n : ℝ) by linarith)
  have hA : 0 < A := div_pos (Real.log_pos (by
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn1
    linarith)) (by linarith)
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨J,hJ,hmass,hgap⟩ := exists_rational_density_rough_nodes hn hs hb hab hu hbig
  let t := fun j p : ℕ => (n-j : ℕ)*
    ((k j p : ℝ)/(n-j : ℕ)-(a : ℝ)/b)^2*
      ((s+j).factorization p : ℝ)*Real.log p
  have ht (j p : ℕ) (hp : p ∈ (s+j).primeFactors) : 0 ≤ t j p := by
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    dsimp [t]
    positivity
  have hterm (j : ℕ) (hj : j ∈ J) (p : ℕ)
      (hp : p ∈ (s+j).primeFactors.filter (n < ·)) :
      ((n : ℝ)/8*η^2)*(((s+j).factorization p : ℝ)*Real.log p) ≤ t j p := by
    obtain ⟨hpf,hpn⟩ := mem_filter.mp hp
    have hjn := mem_range.mp (hJ hj)
    have he : 0 < (s+j).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpf)
    have heA := large_prime_exponent_lt hn1 hs hjn hpn
    have hg := (hgap j hj).2 (k j p) ((s+j).factorization p) he heA.le
      (hocc j hjn p hpf hpn)
    have hsq : η^2 ≤ ((k j p : ℝ)/(n-j : ℕ)-(a : ℝ)/b)^2 := by
      change η ≤ _ at hg
      nlinarith [sq_abs ((k j p : ℝ)/(n-j : ℕ)-(a : ℝ)/b)]
    have hbase := mul_le_mul (hgap j hj).1 hsq (sq_nonneg η)
      (by positivity : (0 : ℝ) ≤ (n-j : ℕ))
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).one_le)
    have hmul := mul_le_mul_of_nonneg_right hbase
      (show 0 ≤ ((s+j).factorization p : ℝ)*Real.log p by positivity)
    simpa only [t,mul_assoc] using hmul
  have hsum := sum_le_sum (s := J) (fun j hj =>
    sum_le_sum (s := (s+j).primeFactors.filter (n < ·)) (fun p hp => hterm j hj p hp))
  simp only [← mul_sum] at hsum
  change ((n : ℝ)/8*η^2)*(∑ j ∈ J, roughNodeLog n (s+j)) ≤ _ at hsum
  have hall : (∑ j ∈ J, ∑ p ∈ (s+j).primeFactors.filter (n < ·), t j p) ≤
      packetEnergySum n s ((a : ℝ)/b) k := by
    apply sum_le_sum_of_subset_of_nonneg hJ
    intro j _ _
    exact sum_nonneg (fun p hp => ht j p (mem_filter.mp hp).1)
  have hstrict := mul_lt_mul_of_pos_left hmass
    (show 0 < (n : ℝ)/8*η^2 by positivity)
  have heq : ((n : ℝ)/8*η^2)*((n : ℝ)/50*Real.log s) =
      (n : ℝ)^2*η^2/400*Real.log s := by ring
  rw [heq] at hstrict
  exact hstrict.trans_le (hsum.trans hall)

/-- Combining the exact-density lower bound with a factor's global energy
retains `b² A²`, in place of the general fourth-power loss. -/
theorem rational_density_bound_of_packet_energy {n s a b : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hb : 2 ≤ b) (hab : a.Coprime b)
    (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s) (k : ℕ → ℕ → ℕ)
    (hocc : ∀ j < n, ∀ p ∈ (s+j).primeFactors, n < p →
      n-j ∣ k j p*(s+j).factorization p)
    (henergy : packetEnergySum n s ((a : ℝ)/b) k <
      3*(n : ℝ)*((a : ℝ)/b)*(1-(a : ℝ)/b)*Real.log s) :
    (n : ℝ) < 1200*(a : ℝ)*(b-a : ℝ)*
      (Real.log ((s : ℝ)+n)/Real.log n)^2 := by
  let A := Real.log ((s : ℝ)+n)/Real.log n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hA : 0 < A := div_pos (Real.log_pos (by
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hn1 : (1 : ℝ) < n := (Real.log_pos_iff hn'.le).mp (by linarith)
    linarith)) (by linarith)
  have hls : 0 < Real.log (s : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn' _) hbig
    rw [Real.log_rpow hn'] at h
    linarith
  have hcombined := (rational_density_packet_energy_lower hn hs hb hab hu hbig k hocc).trans henergy
  have hcancel := (mul_lt_mul_iff_left₀ hls).mp hcombined
  change (n : ℝ)^2*(1/((b : ℝ)*A))^2/400 <
    3*n*((a : ℝ)/b)*(1-(a : ℝ)/b) at hcancel
  have hscale := mul_lt_mul_of_pos_right hcancel
    (show 0 < 400*((b : ℝ)*A)^2 by positivity)
  have heqL : (n : ℝ)^2*(1/((b : ℝ)*A))^2/400*(400*((b : ℝ)*A)^2) = n^2 := by
    field_simp
  have heqR : 3*(n : ℝ)*((a : ℝ)/b)*(1-(a : ℝ)/b)*
      (400*((b : ℝ)*A)^2) = n*(1200*(a : ℝ)*(b-a : ℝ)*A^2) := by
    field_simp
    ring
  rw [heqL,heqR,pow_two] at hscale
  exact (mul_lt_mul_iff_right₀ hn').mp hscale

end Laguerre
