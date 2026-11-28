/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic016
public import Mathlib.Data.Pi.Interval
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.mainterm_cons -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

variable {R : Type*} [CommRing R] {ℓ : ℕ}

/-- Peel the first factor of a falling factorial. -/
lemma descFactorial_succ_eq (n k : ℕ) :
    n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
  have h := Nat.descFactorial_mul_descFactorial (k := 1) (m := k + 1) (n := n)
    (by omega : 1 ≤ k + 1)
  simp only [Nat.add_sub_cancel, Nat.descFactorial_one] at h
  exact (Nat.mul_comm _ _ ▸ h).symm

/-- The number of occurrences of `i` increases by one when `i` is prepended. -/
lemma cnt_cons_same (w : List (Fin ℓ)) (i : Fin ℓ) :
    cnt (i :: w) i = cnt w i + 1 := by
  simp only [cnt, List.countP_cons]
  by_cases h : i = i
  · simp
  · exact absurd rfl h

/-- Prepending `i` does not change the count of any other letter. -/
lemma cnt_cons_ne (w : List (Fin ℓ)) {i j : Fin ℓ} (h : j ≠ i) :
    cnt (i :: w) j = cnt w j := by
  simp only [cnt, List.countP_cons]
  have h' : decide (i = j) = false := by simp [Ne.symm h]
  simp [h']

/-- The `i`-th coordinate of `decr β i` is `β i - 1`. -/
lemma decr_self (β : Fin ℓ → ℕ) (i : Fin ℓ) : decr β i i = β i - 1 := by
  simp [decr]

/-- `decr` does not move any other coordinate. -/
lemma decr_ne (β : Fin ℓ → ℕ) {i j : Fin ℓ} (h : j ≠ i) : decr β i j = β j := by
  rw [decr]
  exact Function.update_of_ne h (β i - 1) β

/-- The per-coordinate factor of `mainTerm`. -/
def mFac (u D : Fin ℓ → R) (w : List (Fin ℓ)) (β : Fin ℓ → ℕ) (j : Fin ℓ) : R :=
  ((β j).descFactorial (cnt w j) : R) * D j ^ (cnt w j) * u j ^ (β j - cnt w j)

/-- `mainTerm` as a product of one factor per coordinate. -/
lemma mainTerm_eq_prod (u D : Fin ℓ → R) (w : List (Fin ℓ)) (β : Fin ℓ → ℕ) :
    mainTerm u D w β = ∏ j, mFac u D w β j := by
  unfold mainTerm mFac
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- Off the special coordinate, prepending `i` just corresponds to `decr`. -/
lemma mFac_cons_ne (u D : Fin ℓ → R) (w : List (Fin ℓ)) (β : Fin ℓ → ℕ)
    {i j : Fin ℓ} (h : j ≠ i) :
    mFac u D (i :: w) β j = mFac u D w (decr β i) j := by
  simp only [mFac, cnt_cons_ne w h, decr_ne β h]

/-- At the special coordinate, prepending `i` multiplies by `β i · D i`. -/
lemma mFac_cons_self (u D : Fin ℓ → R) (w : List (Fin ℓ)) (β : Fin ℓ → ℕ) (i : Fin ℓ) :
    mFac u D (i :: w) β i = (β i : R) * D i * mFac u D w (decr β i) i := by
  have hexp : β i - (cnt w i + 1) = (β i - 1) - cnt w i := by omega
  simp only [mFac, cnt_cons_same w i, decr_self β i, hexp]
  rw [descFactorial_succ_eq, Nat.cast_mul, pow_succ]
  ring

/-- The recursion of the expected main term: prepending an operator to the word lowers the `i`-th exponent by one and multiplies by `β i · D i`. -/
theorem mainterm_cons {R : Type*} [CommRing R] {ℓ : ℕ} (u D : Fin ℓ → R)
    (i : Fin ℓ) (w : List (Fin ℓ)) (β : Fin ℓ → ℕ) :
    mainTerm u D (i :: w) β = (β i : R) * D i * mainTerm u D w (decr β i) := by
  rw [mainTerm_eq_prod, mainTerm_eq_prod]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton i (mFac u D (i :: w) β)
        (fun h => absurd (Finset.mem_univ i) h)]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton i (mFac u D w (decr β i))
        (fun h => absurd (Finset.mem_univ i) h)]
  rw [mFac_cons_self u D w β i]
  have hoff : (∏ j ∈ (Finset.univ : Finset (Fin ℓ)) \ {i}, mFac u D (i :: w) β j)
      = ∏ j ∈ (Finset.univ : Finset (Fin ℓ)) \ {i}, mFac u D w (decr β i) j := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
    exact mFac_cons_ne u D w β hj.2
  rw [hoff]
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.wordof_facts -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

/-- Counting lemma for the `foldr` used in `wordOf`: appending one replicate block per
element of `L`, the `p`-count of the result is the `p`-count of the initial segment plus the
sum of the `p`-counts of the individual blocks. -/
lemma wordOf_foldr_countP {ℓ : ℕ} (g : Fin ℓ → ℕ) (p : Fin ℓ → Bool) (l₀ : List (Fin ℓ)) :
    ∀ L : List (Fin ℓ),
    (L.foldr (fun i acc => acc ++ List.replicate (g i) i) l₀).countP p
      = l₀.countP p + (L.map (fun i => (List.replicate (g i) i).countP p)).sum := by
  intro L
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.countP_append, List.map_cons, List.sum_cons, ih]
    omega

/-- Length lemma for the `foldr` used in `wordOf`. -/
lemma wordOf_foldr_length {ℓ : ℕ} (g : Fin ℓ → ℕ) (l₀ : List (Fin ℓ)) :
    ∀ L : List (Fin ℓ),
    (L.foldr (fun i acc => acc ++ List.replicate (g i) i) l₀).length
      = l₀.length + (L.map g).sum := by
  intro L
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.length_append, List.length_replicate, List.map_cons, List.sum_cons, ih]
    omega

/-- The word attached to a multi-index `α` contains exactly `α i` occurrences of `i`, and its length is `∑ i, α i`. -/
theorem wordof_facts {ℓ : ℕ} (α : Fin ℓ → ℕ) :
    (∀ i : Fin ℓ, cnt (wordOf α) i = α i) ∧ ((wordOf α).length = ∑ i, α i) := by
  constructor
  · intro i
    rw [cnt, wordOf, wordOf_foldr_countP (g := α) (p := fun j => decide (j = i)) (l₀ := [])]
    simp only [List.countP_nil, zero_add]
    have hnod := List.nodup_finRange ℓ
    rw [← List.sum_toFinset (fun j => (List.replicate (α j) j).countP (fun k => decide (k = i))) hnod,
        List.toFinset_finRange]
    rw [Finset.sum_eq_single i]
    · rw [List.countP_replicate]; simp
    · intro b _ hb
      rw [List.countP_replicate]; simp [hb]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [wordOf, wordOf_foldr_length (g := α) (l₀ := [])]
    simp only [List.length_nil, zero_add]
    rw [← List.sum_toFinset α (List.nodup_finRange ℓ), List.toFinset_finRange]

end Work.BW

end

/- SOURCE: Submission.Work.BW.applyl_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `foldl` along the constant word `List.replicate n i` is the `n`-fold iterate of `Λ i`. -/
lemma foldl_replicate_iterate {R : Type*} {ℓ : ℕ} (Λ : Fin ℓ → R → R) (i : Fin ℓ) :
    ∀ (n : ℕ) (x : R), (List.replicate n i).foldl (fun q j => Λ j q) x = (Λ i)^[n] x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

/-- The `foldr`-composition of iterates of the operators agrees with the `foldl` along the word
that lists them index-block by index-block, the last index first. -/
lemma foldr_iterate_eq_foldl_words {R : Type*} {ℓ : ℕ} (Λ : Fin ℓ → R → R) (g : Fin ℓ → ℕ)
    (L : List (Fin ℓ)) (x : R) :
    L.foldr (fun i q => (Λ i)^[g i] q) x
      = (L.foldr (fun i acc => acc ++ List.replicate (g i) i) []).foldl (fun q j => Λ j q) x := by
  induction L generalizing x with
  | nil => rfl
  | cons a t ih =>
    have h1 : (a :: t).foldr (fun i q => (Λ i)^[g i] q) x
        = (Λ a)^[g a] (t.foldr (fun i q => (Λ i)^[g i] q) x) := rfl
    have h2 : (a :: t).foldr (fun i acc => acc ++ List.replicate (g i) i) []
        = (t.foldr (fun i acc => acc ++ List.replicate (g i) i) [])
            ++ List.replicate (g a) a := rfl
    rw [h1, h2, List.foldl_append, foldl_replicate_iterate, ih x]

/-- `applyL` (the `foldr`-composition from `Work.BW.wuestholzDefs`) agrees with `applyWord` applied
to the word `wordOf α` of operators. -/
theorem applyl_eq {R : Type*} [CommRing R] {ℓ : ℕ} (Λ : Fin ℓ → R → R)
    (α : Fin ℓ → ℕ) (x : R) : applyL Λ α x = applyWord Λ (wordOf α) x := by
  unfold applyL applyWord wordOf
  exact foldr_iterate_eq_foldl_words Λ α (List.finRange ℓ) x

end Work.BW

end

/- SOURCE: Submission.Work.BW.extract_coeff -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

variable {R : Type*} [CommRing R] {ℓ : ℕ}

/-- Additivity of `applyWord` over a finite sum. -/
lemma applyWord_sum (Λ : Fin ℓ → R → R) (hadd : ∀ i x y, Λ i (x + y) = Λ i x + Λ i y)
    {ι : Type*} (s : Finset ι) (f : ι → R) (w : List (Fin ℓ)) :
    applyWord Λ w (∑ i ∈ s, f i) = ∑ i ∈ s, applyWord Λ w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact applyWord_zero Λ hadd w
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, applyWord_add Λ hadd, ih]

/-- The expected main term in closed form when the word is `wordOf α`. -/
lemma mainTerm_wordOf (u D : Fin ℓ → R) (α β : Fin ℓ → ℕ) :
    mainTerm u D (wordOf α) β
      = (∏ i, ((β i).descFactorial (α i) : R)) * (∏ i, D i ^ (α i)) *
          (∏ i, u i ^ (β i - α i)) := by
  simp only [mainTerm, (wordof_facts α).1]

/-- The monomial invariant: applying the word `w` of derivations to `c · ∏ i, u i ^ β i` agrees
with `c · mainTerm w β` up to the filtration `J_{∑β + 1 - |w|}`. -/
theorem word_inv (Λ : Fin ℓ → R → R) (u D : Fin ℓ → R) (𝔎 : Ideal R)
    (hadd : ∀ i x y, Λ i (x + y) = Λ i x + Λ i y)
    (hleib : ∀ i x y, Λ i (x * y) = Λ i x * y + x * Λ i y)
    (hcong : ∀ i j, Λ i (u j) - D j * (if i = j then (1 : R) else 0) ∈ 𝔎)
    (w : List (Fin ℓ)) (c : R) (β : Fin ℓ → ℕ) :
    applyWord Λ w (c * ∏ i, u i ^ β i) - c * mainTerm u D w β
      ∈ Jfilt 𝔎 u (Jidx β w.length) := by
  induction w generalizing c β with
  | nil =>
      rw [applyWord_nil, mainTerm_nil, sub_self]
      exact Ideal.zero_mem _
  | cons i w' ih =>
      have hstep : applyWord Λ (i :: w') (c * ∏ j, u j ^ β j)
          = applyWord Λ w' ((Λ i c) * (∏ j, u j ^ β j))
            + applyWord Λ w' ((c * (β i : R) * D i) * (∏ l, u l ^ decr β i l))
            + ∑ j, applyWord Λ w' ((c * ((β j : R) *
                (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                  (∏ l, u l ^ decr β j l)) := by
        have hraw : applyWord Λ (i :: w') (c * ∏ j, u j ^ β j)
            = applyWord Λ w' ((Λ i c) * (∏ j, u j ^ β j))
              + applyWord Λ w' (c * ((β i : R) * D i * (∏ l, u l ^ decr β i l)))
              + ∑ j, applyWord Λ w' (c * ((∏ l, u l ^ decr β j l) * ((β j : R) *
                  (Λ i (u j) - D j * (if i = j then (1 : R) else 0))))) := by
          rw [applyWord_cons, hleib i c (∏ j, u j ^ β j),
              gamma_rule 𝔎 Λ u D hadd hleib hcong i β, mul_add, Finset.mul_sum,
              applyWord_add Λ hadd, applyWord_add Λ hadd, applyWord_sum Λ hadd, ← add_assoc]
        have hb : applyWord Λ w' (c * ((β i : R) * D i * (∏ l, u l ^ decr β i l)))
            = applyWord Λ w' ((c * (β i : R) * D i) * (∏ l, u l ^ decr β i l)) := by
          congr 1; ring
        have hs : (∑ j, applyWord Λ w' (c * ((∏ l, u l ^ decr β j l) * ((β j : R) *
              (Λ i (u j) - D j * (if i = j then (1 : R) else 0))))))
            = ∑ j, applyWord Λ w' ((c * ((β j : R) *
                (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                  (∏ l, u l ^ decr β j l)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_); congr 1; ring
        rw [hraw, hb, hs]
      rw [hstep]
      -- memberships
      have hJt : Jfilt 𝔎 u (Jidx β (w'.length + 1))
          = Jfilt 𝔎 u (Jidx β (i :: w').length) := rfl
      have hkeyA : Jfilt 𝔎 u (Jidx β w'.length) ≤ Jfilt 𝔎 u (Jidx β (w'.length + 1)) :=
        Jfilt_antitone (by simp only [Jidx]; omega)
      have hkeyB : Jfilt 𝔎 u (Jidx (decr β i) w'.length)
          ≤ Jfilt 𝔎 u (Jidx β (w'.length + 1)) :=
        Jfilt_antitone (by
          have h := sum_le_sum_decr_add_one β i
          simp only [Jidx]; omega)
      have hA : applyWord Λ w' ((Λ i c) * ∏ j, u j ^ β j) - (Λ i c) * mainTerm u D w' β
          ∈ Jfilt 𝔎 u (Jidx β (w'.length + 1)) := hkeyA (ih (Λ i c) β)
      have hB : applyWord Λ w' ((c * (β i : R) * D i) * (∏ l, u l ^ decr β i l))
            - (c * (β i : R) * D i) * mainTerm u D w' (decr β i)
          ∈ Jfilt 𝔎 u (Jidx β (w'.length + 1)) := hkeyB (ih (c * (β i : R) * D i) (decr β i))
      have hC : ∀ j, applyWord Λ w' ((c * ((β j : R) *
              (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                (∏ l, u l ^ decr β j l))
            - (c * ((β j : R) * (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                mainTerm u D w' (decr β j)
          ∈ Jfilt 𝔎 u (Jidx β (w'.length + 1)) := by
        intro j
        refine (Jfilt_antitone (by
          have h := sum_le_sum_decr_add_one β j
          simp only [Jidx]; omega)) (ih (c * ((β j : R) *
            (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) (decr β j))
      -- main part memberships
      have hM1 : (Λ i c) * mainTerm u D w' β ∈ Jfilt 𝔎 u (Jidx β (w'.length + 1)) := by
        have hle : Jidx β (w'.length + 1) ≤ mainDeg w' β := by
          have h := sum_le_mainDeg_add w' β
          simp only [Jidx]; omega
        exact (pow_le_Jfilt (𝔎 := 𝔎) (u := u) _)
          (Ideal.mul_mem_left _ _ ((Ideal.pow_le_pow_right hle) (mainTerm_mem w' β)))
      have hM3 : ∀ j, (c * ((β j : R) * (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
            mainTerm u D w' (decr β j) ∈ Jfilt 𝔎 u (Jidx β (w'.length + 1)) := by
        intro j
        have hK : (c * ((β j : R) * (Λ i (u j) - D j * (if i = j then (1 : R) else 0))))
            ∈ 𝔎 := Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hcong i j))
        have hle : Jidx β (w'.length + 1) - 1 ≤ mainDeg w' (decr β j) := by
          have h := sum_decr_le_mainDeg_add w' β j
          have h2 := sum_le_sum_decr_add_one β j
          simp only [Jidx]; omega
        have hmem := (Ideal.pow_le_pow_right hle) (mainTerm_mem (u := u) (D := D) w' (decr β j))
        have hmul : (c * ((β j : R) * (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
            mainTerm u D w' (decr β j) ∈ 𝔎 * Uspan u ^ (Jidx β (w'.length + 1) - 1) :=
          Ideal.mul_mem_mul hK hmem
        exact (mul_pow_le_Jfilt_succ (𝔎 := 𝔎) (u := u) (Jidx β (w'.length + 1) - 1)).trans
          (Jfilt_antitone (by omega)) hmul
      -- assembly
      have h1 : applyWord Λ w' ((Λ i c) * ∏ j, u j ^ β j)
            + applyWord Λ w' ((c * (β i : R) * D i) * (∏ l, u l ^ decr β i l))
            + (∑ j, applyWord Λ w' ((c * ((β j : R) *
                (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                  (∏ l, u l ^ decr β j l)))
            - ((Λ i c) * mainTerm u D w' β
               + (c * (β i : R) * D i) * mainTerm u D w' (decr β i)
               + ∑ j, (c * ((β j : R) *
                   (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                     mainTerm u D w' (decr β j))
          ∈ Jfilt 𝔎 u (Jidx β (w'.length + 1)) := by
        have heq : applyWord Λ w' ((Λ i c) * ∏ j, u j ^ β j)
              + applyWord Λ w' ((c * (β i : R) * D i) * (∏ l, u l ^ decr β i l))
              + (∑ j, applyWord Λ w' ((c * ((β j : R) *
                  (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                    (∏ l, u l ^ decr β j l)))
              - ((Λ i c) * mainTerm u D w' β
                 + (c * (β i : R) * D i) * mainTerm u D w' (decr β i)
                 + ∑ j, (c * ((β j : R) *
                     (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                       mainTerm u D w' (decr β j))
            = (applyWord Λ w' ((Λ i c) * ∏ j, u j ^ β j) - (Λ i c) * mainTerm u D w' β)
              + (applyWord Λ w' ((c * (β i : R) * D i) * (∏ l, u l ^ decr β i l))
                 - (c * (β i : R) * D i) * mainTerm u D w' (decr β i))
              + (∑ j, (applyWord Λ w' ((c * ((β j : R) *
                    (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                      (∏ l, u l ^ decr β j l))
                  - (c * ((β j : R) *
                      (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                        mainTerm u D w' (decr β j))) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [heq]
        exact Ideal.add_mem _ (Ideal.add_mem _ hA hB) (Ideal.sum_mem _ (fun j _ => hC j))
      have h2 : (Λ i c) * mainTerm u D w' β
            + (c * (β i : R) * D i) * mainTerm u D w' (decr β i)
            + (∑ j, (c * ((β j : R) *
                (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                  mainTerm u D w' (decr β j))
            - c * mainTerm u D (i :: w') β
          ∈ Jfilt 𝔎 u (Jidx β (w'.length + 1)) := by
        rw [mainterm_cons]
        have heq : (Λ i c) * mainTerm u D w' β
              + (c * (β i : R) * D i) * mainTerm u D w' (decr β i)
              + (∑ j, (c * ((β j : R) *
                  (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                    mainTerm u D w' (decr β j))
              - c * ((β i : R) * D i * mainTerm u D w' (decr β i))
            = (Λ i c) * mainTerm u D w' β
              + (∑ j, (c * ((β j : R) *
                  (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                    mainTerm u D w' (decr β j)) := by
          ring
        rw [heq]
        exact Ideal.add_mem _ hM1 (Ideal.sum_mem _ (fun j _ => hM3 j))
      have hfin : applyWord Λ w' ((Λ i c) * ∏ j, u j ^ β j)
            + applyWord Λ w' ((c * (β i : R) * D i) * (∏ l, u l ^ decr β i l))
            + (∑ j, applyWord Λ w' ((c * ((β j : R) *
                (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                  (∏ l, u l ^ decr β j l)))
            - c * mainTerm u D (i :: w') β
          = (applyWord Λ w' ((Λ i c) * ∏ j, u j ^ β j)
              + applyWord Λ w' ((c * (β i : R) * D i) * (∏ l, u l ^ decr β i l))
              + (∑ j, applyWord Λ w' ((c * ((β j : R) *
                  (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                    (∏ l, u l ^ decr β j l)))
              - ((Λ i c) * mainTerm u D w' β
                 + (c * (β i : R) * D i) * mainTerm u D w' (decr β i)
                 + ∑ j, (c * ((β j : R) *
                     (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                       mainTerm u D w' (decr β j)))
            + (((Λ i c) * mainTerm u D w' β
                 + (c * (β i : R) * D i) * mainTerm u D w' (decr β i)
                 + ∑ j, (c * ((β j : R) *
                     (Λ i (u j) - D j * (if i = j then (1 : R) else 0)))) *
                       mainTerm u D w' (decr β j))
               - c * mainTerm u D (i :: w') β) := by ring
      rw [hfin, ← hJt]
      exact Ideal.add_mem _ h1 h2

/-- Coefficient extraction (Philippon 4.6–4.7, the algebraic core). -/
theorem extract_coeff {R : Type*} [CommRing R] [Algebra ℂ R] {ℓ : ℕ}
    (𝔎 : Ideal R) (Λ : Fin ℓ → R → R) (u D : Fin ℓ → R)
    (hadd : ∀ i x y, Λ i (x + y) = Λ i x + Λ i y)
    (hleib : ∀ i x y, Λ i (x * y) = Λ i x * y + x * Λ i y)
    (hu : ∀ j, u j ∈ 𝔎)
    (hcong : ∀ i j, Λ i (u j) - D j * (if i = j then (1 : R) else 0) ∈ 𝔎)
    {τ : ℕ} (α : Fin ℓ → ℕ) (hα : ∑ i, α i = τ) (C : (Fin ℓ → ℕ) → R)
    (hX : applyL Λ α (weightedSum u τ C) ∈ 𝔎) :
    ((∏ i, (α i).factorial : ℕ) : R) * (∏ i, D i ^ (α i)) * C α ∈ 𝔎 := by
  classical
  set s : Finset (Fin ℓ → ℕ) :=
    (Fintype.piFinset (fun _ : Fin ℓ => Finset.range (τ + 1))).filter
      (fun β => ∑ i, β i = τ) with hs
  have hterm : ∀ β ∈ s, applyWord Λ (wordOf α) (C β * ∏ i, u i ^ β i)
      - C β * ((∏ i, ((β i).descFactorial (α i) : R)) * (∏ i, D i ^ (α i)) *
          (∏ i, u i ^ (β i - α i))) ∈ 𝔎 := by
    intro β hβ
    rw [hs, Finset.mem_filter] at hβ
    obtain ⟨_, hβsum⟩ := hβ
    have hinv := word_inv Λ u D 𝔎 hadd hleib hcong (wordOf α) (C β) β
    rw [mainTerm_wordOf] at hinv
    have hidx : Jidx β (wordOf α).length = 1 := by
      have hlen := (wordof_facts α).2
      simp only [Jidx, hlen, hβsum, hα]
      omega
    rw [hidx] at hinv
    exact (Jfilt_le_𝔎 hu le_rfl) hinv
  have hsum0 : (∑ β ∈ s, (applyWord Λ (wordOf α) (C β * ∏ i, u i ^ β i)
      - C β * ((∏ i, ((β i).descFactorial (α i) : R)) * (∏ i, D i ^ (α i)) *
          (∏ i, u i ^ (β i - α i))))) ∈ 𝔎 :=
    Ideal.sum_mem _ (fun β hβ => hterm β hβ)
  have hsum1 : (∑ β ∈ s, applyWord Λ (wordOf α) (C β * ∏ i, u i ^ β i))
      - (∑ β ∈ s, C β * ((∏ i, ((β i).descFactorial (α i) : R)) * (∏ i, D i ^ (α i)) *
          (∏ i, u i ^ (β i - α i)))) ∈ 𝔎 := by
    rw [← Finset.sum_sub_distrib]
    exact hsum0
  have hX' : (∑ β ∈ s, applyWord Λ (wordOf α) (C β * ∏ i, u i ^ β i)) ∈ 𝔎 := by
    rw [← applyWord_sum Λ hadd s (fun β => C β * ∏ i, u i ^ β i) (wordOf α)]
    have hws : (∑ β ∈ s, C β * ∏ i, u i ^ β i) = weightedSum u τ C := by
      rw [weightedSum, ← hs]
    rw [hws, ← applyl_eq]
    exact hX
  have hG : (∑ β ∈ s, C β * ((∏ i, ((β i).descFactorial (α i) : R)) * (∏ i, D i ^ (α i)) *
      (∏ i, u i ^ (β i - α i)))) ∈ 𝔎 := by
    have h := Ideal.sub_mem _ hX' hsum1
    convert h using 1
    ring
  have hαmem : α ∈ s := by
    rw [hs, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_range.mpr ?_, hα⟩
    have h : α i ≤ τ := by
      simpa [hα] using Finset.single_le_sum (f := α) (fun j _ => Nat.zero_le (α j))
        (Finset.mem_univ i)
    omega
  have hcollapse : (∑ β ∈ s, C β * ((∏ i, ((β i).descFactorial (α i) : R)) *
      (∏ i, D i ^ (α i)) * (∏ i, u i ^ (β i - α i))))
      = C α * ((∏ i, ((α i).descFactorial (α i) : R)) * (∏ i, D i ^ (α i)) *
          (∏ i, u i ^ (α i - α i))) := by
    refine Finset.sum_eq_single α ?_ ?_
    · intro b hb hne
      rw [hs, Finset.mem_filter] at hb
      obtain ⟨_, hbsum⟩ := hb
      have hex : ∃ i, b i < α i := by
        by_contra hcon
        push_neg at hcon
        refine hne (funext fun i => ?_)
        have hsum : ∑ j, (b j - α j) = 0 := by
          have h1 : ∑ j, b j = ∑ j, α j + ∑ j, (b j - α j) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun j _ => (Nat.add_sub_of_le (hcon j)).symm)
          rw [hbsum, hα] at h1
          omega
        have hle := Finset.single_le_sum (f := fun j => b j - α j)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        have hz : b i - α i = 0 := by omega
        have hge : α i ≤ b i := hcon i
        omega
      obtain ⟨i0, hi0⟩ := hex
      have hzero : ((b i0).descFactorial (α i0) : R) = 0 := by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi0, Nat.cast_zero]
      have hprod : (∏ i, ((b i).descFactorial (α i) : R)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) hzero
      rw [hprod]
      ring
    · intro hnot
      exact absurd hαmem hnot
  have hval : C α * ((∏ i, ((α i).descFactorial (α i) : R)) * (∏ i, D i ^ (α i)) *
      (∏ i, u i ^ (α i - α i)))
      = ((∏ i, (α i).factorial : ℕ) : R) * (∏ i, D i ^ (α i)) * C α := by
    simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one]
    rw [← Nat.cast_prod]
    ring
  rw [hcollapse] at hG
  rw [hval] at hG
  exact hG

end Work.BW

end

/- SOURCE: Submission.Work.BW.indep_localization -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `monoPow` is compatible with ring homomorphisms: `f (∏ uᵢ^βᵢ) = ∏ (f uᵢ)^βᵢ`. -/
lemma map_monoPow {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {ℓ : ℕ}
    (u : Fin ℓ → R) (β : Fin ℓ → ℕ) :
    f (monoPow u β) = monoPow (fun i => f (u i)) β := by
  simp [monoPow, map_prod, map_pow]

/-- The image of the weighted sum commutes with `monoPow`: applying a ring hom to
`∑_{|β|=τ} C β · u^β` gives `∑_{|β|=τ} (f ∘ C) β · (f ∘ u)^β`. -/
lemma map_weightedSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ℓ τ : ℕ}
    (C : (Fin ℓ → ℕ) → R) (u : Fin ℓ → R) :
    f (∑ β ∈ weightFinset ℓ τ, C β * monoPow u β)
      = ∑ β ∈ weightFinset ℓ τ, f (C β) * monoPow (fun i => f (u i)) β := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun β _ => by rw [map_mul, map_monoPow])

/-- Clear denominators: the independence of the degree-`τ` monomials in the `uᵢ` modulo
`J + 𝔓^{τ+1}` passes from `R` to a localization `S` (multiply by a common denominator from the
submonoid `M`, using `IsLocalization.exist_integer_multiples_of_finite`). -/
theorem indep_localization {R : Type*} [CommRing R] {M : Submonoid R} {S : Type*} [CommRing S]
    [Algebra R S] [IsLocalization M S] {ℓ : ℕ} (J 𝔓 : Ideal R) (u : Fin ℓ → R) (τ : ℕ)
    (hR : ∀ C : (Fin ℓ → ℕ) → R,
      algebraMap R S (∑ β ∈ weightFinset ℓ τ, C β * monoPow u β)
        ∈ Ideal.map (algebraMap R S) (J + 𝔓 ^ (τ + 1)) →
      ∀ α ∈ weightFinset ℓ τ, C α ∈ 𝔓)
    (C : (Fin ℓ → ℕ) → S)
    (hmem : (∑ β ∈ weightFinset ℓ τ, C β * monoPow (fun i => algebraMap R S (u i)) β)
        ∈ Ideal.map (algebraMap R S) J + (Ideal.map (algebraMap R S) 𝔓) ^ (τ + 1)) :
    ∀ α ∈ weightFinset ℓ τ, C α ∈ Ideal.map (algebraMap R S) 𝔓 := by
  classical
  -- Clear the denominators of the finitely many values `C β`, `β ∈ weightFinset ℓ τ`.
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finset M ((weightFinset ℓ τ).image C)
  have hb' : ∀ β : Fin ℓ → ℕ, β ∈ weightFinset ℓ τ →
      ∃ x : R, algebraMap R S x = (b : R) • C β := by
    intro β hβ
    have hmem_img : C β ∈ (weightFinset ℓ τ).image C := Finset.mem_image_of_mem C hβ
    have h := hb (C β) hmem_img
    rw [IsLocalization.IsInteger] at h
    exact h
  obtain ⟨x, hx⟩ : ∃ x : (Fin ℓ → ℕ) → R,
      ∀ β (h : β ∈ weightFinset ℓ τ), algebraMap R S (x β) = (b : R) • C β := by
    refine ⟨fun β => if h : β ∈ weightFinset ℓ τ then Classical.choose (hb' β h) else 0, ?_⟩
    intro β h
    simp only [dif_pos h]
    exact Classical.choose_spec (hb' β h)
  -- Multiplying the localized relation by `b` exhibits it as the image of an integral relation.
  have hkey : algebraMap R S (∑ β ∈ weightFinset ℓ τ, x β * monoPow u β)
      = (b : R) •
          (∑ β ∈ weightFinset ℓ τ, C β * monoPow (fun i => algebraMap R S (u i)) β) := by
    rw [map_weightedSum, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun β hβ => by
      rw [hx β hβ, Algebra.smul_def, Algebra.smul_def, mul_assoc])
  have hb_mem : (b : R) •
        (∑ β ∈ weightFinset ℓ τ, C β * monoPow (fun i => algebraMap R S (u i)) β)
      ∈ Ideal.map (algebraMap R S) J + (Ideal.map (algebraMap R S) 𝔓) ^ (τ + 1) := by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ (algebraMap R S (b : R)) hmem
  have hI_eq : Ideal.map (algebraMap R S) (J + 𝔓 ^ (τ + 1))
      = Ideal.map (algebraMap R S) J + (Ideal.map (algebraMap R S) 𝔓) ^ (τ + 1) := by
    change Ideal.map (algebraMap R S) (J ⊔ 𝔓 ^ (τ + 1))
      = Ideal.map (algebraMap R S) J ⊔ (Ideal.map (algebraMap R S) 𝔓) ^ (τ + 1)
    rw [Ideal.map_sup, Ideal.map_pow]
  have hxmem : ∀ α ∈ weightFinset ℓ τ, x α ∈ 𝔓 := by
    refine hR x ?_
    rw [hkey, hI_eq]
    exact hb_mem
  intro α hα
  have h1 : algebraMap R S (x α) ∈ Ideal.map (algebraMap R S) 𝔓 :=
    Ideal.mem_map_of_mem (algebraMap R S) (hxmem α hα)
  rw [hx α hα] at h1
  -- `algebraMap b` is a unit of `S`, so we may divide the membership by it.
  obtain ⟨v, hv⟩ := IsLocalization.map_units S b
  have hCα : C α = (↑(v⁻¹) : S) * ((b : R) • C α) := by
    rw [Algebra.smul_def, ← hv, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hCα]
  exact Ideal.mul_mem_left (Ideal.map (algebraMap R S) 𝔓) (↑(v⁻¹) : S) h1

end Work.BW

end

/- SOURCE: Submission.Work.BW.chiMat_rank -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The rank of the matrix of linear forms `chiFun` is `ℓ = dim W − dim (W ∩ Lie G')`, both for
`ε = true` (the `ρ` character rows) and for `ε = false` (adding the `G_a`-coordinate).  For
`ε = false` this is immediate from `ellW_eq_rank`; for `ε = true` one rewrites
`chiFun M (w k) (uIdxEmb j)` (where `uIdxEmb (ε := true) j = Fin.castSucc j`) to
`∑ i, M j i * w k i.succ`.  Both conjuncts close with a single `rw [ellW_eq_rank …]` plus the
`Fin`-index bookkeeping. -/
theorem chiMat_rank {N q ρ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (M : Fin ρ → Fin N → ℤ) :
    (chiMat w M true).rank = ellW w true M ∧ (chiMat w M false).rank = ellW w false M := by
  constructor
  · rw [(ellW_eq_rank w M).1]
    have hmat : chiMat w M true =
        Matrix.of (fun (j : Fin ρ) (k : Fin q) => ∑ i : Fin N, (M j i : ℂ) * w k i.succ) := by
      ext j k
      simp only [chiMat, Matrix.of_apply]
      rw [show uIdxEmb (ε := true) j = Fin.castSucc j from Fin.ext rfl, chiFun_castSucc]
    rw [hmat]
  · rw [(ellW_eq_rank w M).2]
    have hmat : chiMat w M false =
        Matrix.of (fun (j : Fin (ρ + 1)) (k : Fin q) => chiFun M (w k) j) := by
      ext j k
      simp only [chiMat, Matrix.of_apply]
      rw [show uIdxEmb (ε := false) j = j from Fin.ext rfl]
    rw [hmat]

end Work.BW

end

/- SOURCE: Submission.Work.BW.minor_congruence -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

/-- Dualising the generators: if `derH (w k) (u j) ≡ A j k • D j` modulo `𝔓` and `A` has rank `ℓ`,
then an invertible `ℓ × ℓ` minor `A.submatrix Ji Ki` produces coefficients `c` with
`Λ i := ∑ a, c i a • derH (w (Ki a))` satisfying `Λ i (u (Ji b)) ≡ D (Ji b) · δᵢ_b` modulo `𝔓`.
Take `c i a := (A.submatrix Ji Ki)⁻¹ a i` and use `(A.submatrix Ji Ki) * (A.submatrix Ji Ki)⁻¹ = 1`
(so `∑ a, c i a * A (Ji b) (Ki a) = δᵢ_b`). -/
theorem minor_congruence {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (𝔓 : Ideal (MR N)) {ℓ n : ℕ}
    (A : Matrix (Fin n) (Fin q) ℂ) (u D : Fin n → MR N) (hrank : A.rank = ℓ)
    (hder : ∀ (j : Fin n) (k : Fin q), derH (w k) (u j) - A j k • D j ∈ 𝔓) :
    ∃ (Ji : Fin ℓ ↪ Fin n) (Ki : Fin ℓ ↪ Fin q) (c : Fin ℓ → Fin ℓ → ℂ),
      ∀ i b, opOf (fun a : Fin ℓ => w (Ki a)) c i (u (Ji b))
          - D (Ji b) * (if i = b then 1 else 0) ∈ 𝔓 := by
  classical
  obtain ⟨Ji, Ki, hdet⟩ := exists_minor A hrank
  refine ⟨Ji, Ki, fun i a => (A.submatrix Ji Ki)⁻¹ a i, ?_⟩
  intro i b
  -- The scalar collapsing: `∑ k, (A.submatrix Ji Ki)⁻¹ k i * A (Ji b) (Ki k) = δᵢ_b`.
  have hsum : (∑ k, (A.submatrix Ji Ki)⁻¹ k i * A (Ji b) (Ki k))
      = (if i = b then (1 : ℂ) else 0) := by
    have h1 : (∑ k, (A.submatrix Ji Ki)⁻¹ k i * A (Ji b) (Ki k))
        = ((A.submatrix Ji Ki) * (A.submatrix Ji Ki)⁻¹) b i := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.submatrix_apply, mul_comm]
    rw [h1, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  -- The diagonal matrix `δᵢ_b` acts as multiplication by the scalar `δᵢ_b` on the algebra.
  have hif : D (Ji b) * (if i = b then 1 else 0)
      = (if i = b then (1 : ℂ) else 0) • D (Ji b) := by
    have hite : (if i = b then (1 : MR N) else 0)
        = algebraMap ℂ (MR N) (if i = b then (1 : ℂ) else 0) := by
      by_cases h : i = b <;> simp [h]
    rw [hite, Algebra.smul_def, mul_comm]
  -- Rewrite the operator as the sum of the (small) error terms plus the diagonal term.
  have key : opOf (fun a : Fin ℓ => w (Ki a)) (fun i a => (A.submatrix Ji Ki)⁻¹ a i)
        i (u (Ji b)) - D (Ji b) * (if i = b then 1 else 0)
      = ∑ k, (A.submatrix Ji Ki)⁻¹ k i •
          (derH (w (Ki k)) (u (Ji b)) - A (Ji b) (Ki k) • D (Ji b)) := by
    simp only [opOf]
    rw [hif, ← hsum, Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_sub, smul_smul]
  rw [key]
  -- Each summand lies in `𝔓`, so the sum does.
  apply Ideal.sum_mem
  intro k _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (hder (Ji b) (Ki k))

end Work.BW

end

/- SOURCE: Submission.Work.BW.indep_of_cong -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Additivity of the constant-coefficient operator `opOf w c i`. -/
private lemma bwLocal769_opOf_add {N q ℓ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (c : Fin ℓ → Fin q → ℂ)
    (i : Fin ℓ) (F G : MR N) : opOf w c i (F + G) = opOf w c i F + opOf w c i G := by
  unfold opOf
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [(derH_derivation w).2.1 k F G, smul_add]

/-- Leibniz rule for the constant-coefficient operator `opOf w c i`. -/
private lemma bwLocal769_opOf_mul {N q ℓ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (c : Fin ℓ → Fin q → ℂ)
    (i : Fin ℓ) (F G : MR N) : opOf w c i (F * G) = opOf w c i F * G + F * opOf w c i G := by
  unfold opOf
  trans ∑ k, (c i k • derH (w k) F * G + F * (c i k • derH (w k) G))
  · exact Finset.sum_congr rfl fun k _ => by
      rw [(derH_derivation w).1 k F G, smul_add, smul_mul_assoc, mul_smul_comm]
  · rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

/-- An additive map commutes with iterates. -/
private lemma bwLocal769_iterate_add_of_additive {α : Type*} [AddCommMonoid α] (f : α → α)
    (hf : ∀ x y, f (x + y) = f x + f y) (n : ℕ) (x y : α) :
    f^[n] (x + y) = f^[n] x + f^[n] y := by
  induction n generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, hf x y, ih (f x) (f y)]

/-- Additivity of `applyL` in its argument, for a family of additive operators. -/
private lemma bwLocal769_applyL_map_add {R : Type*} [AddCommMonoid R] {ℓ : ℕ} (Λ : Fin ℓ → R → R)
    (hadd : ∀ i x y, Λ i (x + y) = Λ i x + Λ i y) (α : Fin ℓ → ℕ) (x y : R) :
    applyL Λ α (x + y) = applyL Λ α x + applyL Λ α y := by
  unfold applyL
  induction (List.finRange ℓ) with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldr_cons]
    rw [ih, bwLocal769_iterate_add_of_additive (Λ i) (hadd i) (α i)]

/-- A finite product of elements outside a prime ideal is outside it. -/
private lemma bwLocal769_prod_notMem_of_forall_notMem {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I.IsPrime) {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, f i ∉ I) :
    ∏ i ∈ s, f i ∉ I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    intro h1
    exact hI.ne_top (Submodule.eq_top_iff'.mpr fun x => by
      simpa using Ideal.mul_mem_left I x h1)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hmem
    rcases hI.mem_or_mem hmem with h1 | h1
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) h1

/-- A power of an element outside a prime ideal is outside it. -/
private lemma bwLocal769_pow_notMem_of_notMem {R : Type*} [CommRing R] {I : Ideal R} (hI : I.IsPrime)
    {x : R} (hx : x ∉ I) : ∀ n, x ^ n ∉ I := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    intro h1
    exact hI.ne_top (Submodule.eq_top_iff'.mpr fun y => by
      simpa using Ideal.mul_mem_left I y h1)
  | succ n ih => rw [pow_succ]; exact fun h => (hI.mem_or_mem h).elim ih hx

/-- The independence of the weighted monomials modulo `J + 𝔓^{τ+1}` (Philippon 4.6–4.7),
given the dual congruences.  For the operators `Λ i = ∑ a, c i a • derH (w (K a))` with
`Λ i (u j) ≡ D j · δᵢⱼ` modulo `𝔓`, `u j ∈ 𝔓`, `D j ∉ 𝔓`, and `applyH w t (J) ⊆ 𝔓` for
`∑ t ≤ T`: if `∑_{|β|=τ} C β · u^β ∈ J + 𝔓^{τ+1}` (with `τ ≤ T`, coefficients in `MR N`), then
every `C α ∈ 𝔓`.  Proof: clear denominators (multiply by `m ∈ 𝔓.primeCompl`), apply the
extraction lemma `extract_coeff` to the order-`τ` operator `Λ^α` — whose value on an element of
`J` lies in `𝔓` (via `applyL_mem_span` and `hT`) and on an element of `𝔓^{τ+1}` lies in `𝔓` (via
`applyL_pow_le`) — and cancel the non-vanishing factors `(∏ αᵢ!)`, `∏ Dᵢ^{αᵢ}`, `m`. -/
theorem indep_of_cong {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (𝔓 : Ideal (MR N))
    (hprime : 𝔓.IsPrime) (J : Ideal (MR N)) (T : ℕ)
    (hT : ∀ F ∈ J, ∀ t : Fin q → ℕ, ∑ k, t k ≤ T → applyH w t F ∈ 𝔓)
    {ℓ : ℕ} (u D : Fin ℓ → MR N) (c : Fin ℓ → Fin ℓ → ℂ) (K : Fin ℓ → Fin q)
    (hu : ∀ j, u j ∈ 𝔓) (hD : ∀ j, D j ∉ 𝔓)
    (hcong : ∀ i j, opOf (fun a : Fin ℓ => w (K a)) c i (u j)
        - D j * (if i = j then (1 : MR N) else 0) ∈ 𝔓) :
    ∀ (τ : ℕ), τ ≤ T → ∀ C : (Fin ℓ → ℕ) → MR N,
      algebraMap (MR N) (Localization.AtPrime 𝔓)
          (∑ β ∈ weightFinset ℓ τ, C β * monoPow u β)
        ∈ Ideal.map (algebraMap (MR N) (Localization.AtPrime 𝔓)) (J + 𝔓 ^ (τ + 1)) →
      ∀ α ∈ weightFinset ℓ τ, C α ∈ 𝔓 := by
  classical
  haveI := hprime
  intro τ hτ C hmem α hα
  have hαsum : ∑ i, α i = τ := (Finset.mem_filter.mp hα).2
  obtain ⟨m, hm, hmem'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (𝔓.primeCompl)
      (Localization.AtPrime 𝔓) (J + 𝔓 ^ (τ + 1))
      (∑ β ∈ weightFinset ℓ τ, C β * monoPow u β)).mp hmem
  have hm' : m ∉ 𝔓 := hm
  have hX : applyL (fun i : Fin ℓ => opOf (fun a : Fin ℓ => w (K a)) c i) α
      (weightedSum u τ (fun β => m * C β)) ∈ 𝔓 := by
    have heq : weightedSum u τ (fun β => m * C β)
        = m * (∑ β ∈ weightFinset ℓ τ, C β * monoPow u β) := by
      rw [weightedSum_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    rw [heq]
    obtain ⟨j, hjJ, hjPow, hjP, hsum⟩ := Submodule.mem_sup.mp hmem'
    rw [← hsum]
    rw [bwLocal769_applyL_map_add (fun i : Fin ℓ => opOf (fun a : Fin ℓ => w (K a)) c i)
      (fun i => bwLocal769_opOf_add (fun a : Fin ℓ => w (K a)) c i) α j hjPow]
    refine Submodule.add_mem _ ?_ ?_
    · have hsub : Submodule.span ℂ
          {y : MR N | ∃ t : Fin q → ℕ, (∑ k, t k ≤ ∑ i, α i) ∧ y = applyH w t j}
          ≤ Submodule.restrictScalars ℂ 𝔓 := by
        rw [Submodule.span_le]
        rintro y ⟨t, ht, rfl⟩
        exact hT j hjJ t (le_trans (le_trans ht (le_of_eq hαsum)) hτ)
      exact hsub (applyL_mem_span w c K j α)
    · have hm1 : τ + 1 - ∑ i, α i = 1 := by rw [hαsum]; omega
      have h2 : applyL (fun i : Fin ℓ => opOf (fun a : Fin ℓ => w (K a)) c i) α hjPow ∈ 𝔓 := by
        have h := applyL_pow_le (fun i : Fin ℓ => opOf (fun a : Fin ℓ => w (K a)) c i)
          (fun i => bwLocal769_opOf_add (fun a : Fin ℓ => w (K a)) c i)
          (fun i => bwLocal769_opOf_mul (fun a : Fin ℓ => w (K a)) c i) 𝔓 (m := τ + 1) α
          (by rw [hαsum]; exact Nat.le_succ τ) hjPow hjP
        rwa [hm1, pow_one] at h
      exact h2
  have hbig := extract_coeff 𝔓 (fun i : Fin ℓ => opOf (fun a : Fin ℓ => w (K a)) c i)
    u D (fun i => bwLocal769_opOf_add (fun a : Fin ℓ => w (K a)) c i) (fun i => bwLocal769_opOf_mul (fun a : Fin ℓ => w (K a)) c i) hu hcong α hαsum
    (fun β => m * C β) hX
  have hfac : IsUnit (((∏ i, (α i).factorial : ℕ) : MR N)) := by
    rw [show ((∏ i, (α i).factorial : ℕ) : MR N)
        = algebraMap ℂ (MR N) ((∏ i, (α i).factorial : ℕ) : ℂ) from
      (map_natCast (algebraMap ℂ (MR N)) (∏ i, (α i).factorial)).symm]
    refine IsUnit.map _ (isUnit_iff_ne_zero.mpr ?_)
    simp only [Nat.cast_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
  have hAnot : ((∏ i, (α i).factorial : ℕ) : MR N) ∉ 𝔓 :=
    fun h => hprime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔓 h hfac)
  have hBnot : (∏ i, D i ^ (α i)) ∉ 𝔓 :=
    bwLocal769_prod_notMem_of_forall_notMem hprime fun i _ => bwLocal769_pow_notMem_of_notMem hprime (hD i) (α i)
  have hAB : ((∏ i, (α i).factorial : ℕ) : MR N) * (∏ i, D i ^ (α i)) ∉ 𝔓 :=
    fun h => (hprime.mem_or_mem h).elim hAnot hBnot
  rcases hprime.mem_or_mem hbig with h1 | h1
  · exact absurd h1 hAB
  · rcases hprime.mem_or_mem h1 with h2 | h2
    · exact absurd h2 hm'
    · exact h2

end Work.BW

end

/- SOURCE: Submission.Work.BW.wuestholz_length -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Wüstholz's multiplicity estimate (Philippon 4.6–4.7)

Let `𝔓 = subIdeal N ρ ε M` be the ideal of the connected subgroup
`G' = G_a^ε × ker 𝒵 ⊂ G = G_a × G_m^N`, and let `ℓ = dim W − dim (W ∩ Lie G')` be the rank of
the matrix of linear forms cutting out `Lie G'` (the `ρ` character rows, plus the
`G_a`-coordinate when `ε = false`).  If `𝔓` is a minimal prime of `J` and every product of at
most `T` of the invariant derivations `derH (w k)` maps `J` into `𝔓`, then the primary component
of `J` at `𝔓` has length at least the number `C(T+ℓ,ℓ)` of monomials of degree `≤ T` in `ℓ`
variables.

The proof follows Philippon 4.6–4.7.  Since `derH w (χ^{M} - 1) ≡ (M · w) · χ^{M} - 1` and
`derH w (X₀₁) = w₀X₀₀` modulo `𝔓`, the matrix `A` of linear forms has rank `ℓ`
(`Work.BW.chiMat_rank`); an invertible `ℓ × ℓ` minor dualises it into derivations `Λ i` with
`Λ i (u j) ≡ D j δᵢⱼ` (`Work.BW.minor_congruence`).  The coefficient extraction
(`Work.BW.extract_coeff`) then shows that the degree-`τ` monomials in the `uᵢ` are independent
modulo `J + 𝔓^{τ+1}` (`Work.BW.indep_of_cong`), this passes to the local ring
(`Work.BW.indep_localization`), and the degree filtration gives the length bound
(`Work.BW.coheight_ge_of_indep`).
-/

namespace Work.BW

lemma applyH_zero {N' q' : ℕ} (w : Fin q' → Fin (N' + 1) → ℂ) (F : MR N') :
    applyH w 0 F = F := by
  unfold applyH
  induction (List.finRange q') with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldr_cons]
    simpa using ih

/-- The core of the argument: Wüstholz's length bound for the abstract matrix of linear forms. -/
theorem core {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (𝔓 : Ideal (MR N)) (hprime : 𝔓.IsPrime)
    (J : Ideal (MR N)) (hJ : 𝔓 ∈ J.minimalPrimes) (T : ℕ)
    (hT : ∀ F ∈ J, ∀ t : Fin q → ℕ, ∑ k, t k ≤ T → applyH w t F ∈ 𝔓)
    {ℓ n : ℕ} (A : Matrix (Fin n) (Fin q) ℂ) (u D : Fin n → MR N)
    (hrank : A.rank = ℓ) (hu : ∀ j, u j ∈ 𝔓) (hD : ∀ j, D j ∉ 𝔓)
    (hder : ∀ (j : Fin n) (k : Fin q), derH (w k) (u j) - A j k • D j ∈ 𝔓) :
    ((T + ℓ).choose ℓ : ℕ∞) ≤ primLen J 𝔓 := by
  classical
  haveI := hprime
  -- dualise the generators
  obtain ⟨Ji, Ki, c, hcong⟩ := minor_congruence w 𝔓 A u D hrank hder
  -- the independence of the monomials modulo `J + 𝔓^{τ+1}`
  have hindR := indep_of_cong w 𝔓 hprime J T hT (fun b => u (Ji b)) (fun b => D (Ji b)) c Ki
    (fun b => hu (Ji b)) (fun b => hD (Ji b)) hcong
  -- the target ideal of the localization is proper
  have h𝔓ne : Ideal.map (algebraMap (MR N) (Localization 𝔓.primeCompl)) 𝔓 ≠ ⊤ := by
    intro htop
    have h1 : (1 : Localization 𝔓.primeCompl) ∈
        Ideal.map (algebraMap (MR N) (Localization 𝔓.primeCompl)) 𝔓 := by
      rw [htop]; exact Submodule.mem_top
    rw [show (1 : Localization 𝔓.primeCompl)
        = algebraMap (MR N) (Localization 𝔓.primeCompl) 1 from (map_one _).symm] at h1
    obtain ⟨m, hm, hm1⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := 𝔓.primeCompl)
      (S := Localization 𝔓.primeCompl) 𝔓 1).mp h1
    exact hm (by simpa using hm1)
  -- clearing denominators
  have hindS : ∀ (τ : ℕ), τ ≤ T → ∀ C : (Fin ℓ → ℕ) → Localization 𝔓.primeCompl,
      (∑ β ∈ weightFinset ℓ τ, C β
          * monoPow (fun i => algebraMap (MR N) (Localization 𝔓.primeCompl) (u (Ji i))) β)
        ∈ Ideal.map (algebraMap (MR N) (Localization 𝔓.primeCompl)) J
          + (Ideal.map (algebraMap (MR N) (Localization 𝔓.primeCompl)) 𝔓) ^ (τ + 1) →
      ∀ α ∈ weightFinset ℓ τ,
        C α ∈ Ideal.map (algebraMap (MR N) (Localization 𝔓.primeCompl)) 𝔓 := by
    intro τ hτ C hmem
    exact indep_localization (M := 𝔓.primeCompl) (S := Localization 𝔓.primeCompl) J 𝔓
      (fun b => u (Ji b)) τ (fun C' hC' => hindR τ hτ C' hC') C hmem
  -- the degree filtration
  have hco : (((T + ℓ).choose ℓ : ℕ) : ℕ∞)
      ≤ Order.coheight (Ideal.map (algebraMap (MR N) (Localization 𝔓.primeCompl)) J) := by
    refine coheight_ge_of_indep (Ideal.map (algebraMap (MR N) (Localization 𝔓.primeCompl)) J)
      (Ideal.map (algebraMap (MR N) (Localization 𝔓.primeCompl)) 𝔓)
      (fun i => algebraMap (MR N) (Localization 𝔓.primeCompl) (u (Ji i))) ?_ ?_ ?_ ?_
    · refine Ideal.map_mono ?_
      intro x hx
      simpa only [applyH_zero] using hT x hx 0 (by simp)
    · exact h𝔓ne
    · exact fun i => Ideal.mem_map_of_mem _ (hu (Ji i))
    · exact fun τ hτ C hmem => hindS τ hτ C hmem
  rw [primLen, dif_pos hprime, Module.length_quotient]
  exact hco

/-- B3b (Philippon 4.6–4.7, Wüstholz). If `I(G')` is a minimal prime of `J` and `δ^t J ⊆ I(G')`
for all `|t| ≤ T`, then the primary component of `J` at `I(G')` has length `≥ C(T + ℓ, ℓ)`,
`ℓ = dim W − dim (W ∩ Lie G')`. Proof: pick `u_j ∈ I(G')` (homogenised `χ^{M_j} − 1`, and `X₀₁`
if `ε = false`) and `ℓ` derivations in `W` with `δ_i u_j ≡ δ_{ij}` mod `I(G')` (4.6: the matrix
`(δ_{w_k} u_j)` is constant on `G'` of rank `ℓ`); for each `τ ≤ T` the monomials `u^α`, `|α| = τ`,
are independent over the residue field modulo `J + I(G')^{τ+1}` (apply `δ^{α}`); sum the graded
pieces of `(R/J)_{I(G')}`. Size 2.5–4k. -/
theorem wuestholz_length {N q ρ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (ε : Bool)
    (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) (J : Ideal (MR N))
    (hJ : subIdeal N ρ ε M ∈ J.minimalPrimes) (T : ℕ)
    (hT : ∀ F ∈ J, ∀ t : Fin q → ℕ, ∑ k, t k ≤ T → applyH w t F ∈ subIdeal N ρ ε M) :
    (((T + ellW w ε M).choose (ellW w ε M) : ℕ) : ℕ∞) ≤ primLen J (subIdeal N ρ ε M) := by
  cases ε with
  | false =>
    obtain ⟨-, hrank⟩ := chiMat_rank w M
    exact core (w := w) (𝔓 := subIdeal N ρ false M) hJ.1.1 (J := J) hJ T hT
      (A := chiMat w M false) (u := fun j => uGen M false (uIdxEmb (ε := false) j))
      (D := fun j => chiMon M false (uIdxEmb (ε := false) j)) hrank
      (fun j => (uGen_facts M false).2.1 (uIdxEmb (ε := false) j))
      (fun j => (uGen_facts M false).2.2.1 (uIdxEmb (ε := false) j) (Or.inr rfl))
      (fun j k => (uGen_facts M false).1 (uIdxEmb (ε := false) j) (w k))
  | true =>
    obtain ⟨hrank, -⟩ := chiMat_rank w M
    exact core (w := w) (𝔓 := subIdeal N ρ true M) hJ.1.1 (J := J) hJ T hT
      (A := chiMat w M true) (u := fun j => uGen M true (uIdxEmb (ε := true) j))
      (D := fun j => chiMon M true (uIdxEmb (ε := true) j)) hrank
      (fun j => (uGen_facts M true).2.1 (uIdxEmb (ε := true) j))
      (fun j => (uGen_facts M true).2.2.1 (uIdxEmb (ε := true) j) (Or.inl j.isLt))
      (fun j k => (uGen_facts M true).1 (uIdxEmb (ε := true) j) (w k))

end Work.BW

end

/- SOURCE: Submission.Work.BW.primLen_map_ringEquiv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

/-!
# `primLen` is invariant under a ring automorphism

`primLen I p` (`DefsMult.lean`) is the length of the local ring `(R/I)_p` (and `0` when `p` is
not prime). This file proves that it is invariant under a ring automorphism `e : R ≃+* R`:

  `primLen (I.map e) (p.map e) = primLen I p`.

The proof is assembled from three independent pieces, all proved below:

* `moduleLength_ringEquiv` : the length of a module is invariant under a semilinear additive
  equivalence `f : M ≃+ N` over a ring equivalence `φ : R ≃+* S` (i.e. `f (r • m) = φ r • f m`).
  This is proved by transporting the lattice of submodules along `f` and using that
  `Module.length` is the Krull dimension of the submodule lattice (`Module.coe_length`).
* `moduleLength_quotient_ringEquiv` : if `J = I.map φ` for a ring equivalence `φ : R ≃+* S`, then
  the quotients `R ⧸ I` and `S ⧸ J` have the same length as modules over their respective rings
  (`Ideal.quotientEquiv` provides the semilinear equivalence).
* `atPrime_map_ringEquiv` : a ring automorphism `e` induces a ring equivalence
  `Localization.AtPrime (p.map e) ≃+* Localization.AtPrime p` sending `algebraMap r` to
  `algebraMap (e.symm r)` (`IsLocalization.ringEquivOfRingEquiv`).

Feeding the localization equivalence into the second piece (after transporting the extended
ideal along it, `Ideal.map_map` plus `Ideal.map_of_equiv`) gives the prime case of the target;
the remaining (non-prime) case is vacuous since `p.map e` is prime iff `p` is prime.
-/

namespace Work.BW

/-- **Length is invariant under a semilinear additive equivalence.** If `φ : R ≃+* S` is a ring
equivalence and `f : M ≃+ N` is an additive equivalence with `f (r • m) = φ r • f m`, then `M`
and `N` have the same length over `R` and `S` respectively. -/
theorem moduleLength_ringEquiv {R S : Type*} [Ring R] [Ring S]
    {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module S N]
    (φ : R ≃+* S) (f : M ≃+ N) (hf : ∀ (r : R) (m : M), f (r • m) = φ r • f m) :
    Module.length R M = Module.length S N := by
  let F : M →ₛₗ[(φ : R →+* S)] N := { toFun := f, map_add' := f.map_add, map_smul' := hf }
  haveI : RingHomSurjective (φ : R →+* S) := ⟨φ.surjective⟩
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective F f.bijective)]

/-- **Lengths of quotients by corresponding ideals under a ring equivalence.** If `φ : R ≃+* S`
is a ring equivalence and `J = I.map φ`, then `R ⧸ I` (as an `R`-module) and `S ⧸ J` (as an
`S`-module) have the same length. -/
theorem moduleLength_quotient_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (I : Ideal R) (J : Ideal S) (h : J = Ideal.map (φ : R →+* S) I) :
    Module.length R (R ⧸ I) = Module.length S (S ⧸ J) := by
  refine moduleLength_ringEquiv φ (Ideal.quotientEquiv I J φ h).toAddEquiv (fun r x => ?_)
  show Ideal.quotientEquiv I J φ h (r • x) = φ r • Ideal.quotientEquiv I J φ h x
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1

/-- **Localization at a prime ideal transported along a ring automorphism.** For `e : R ≃+* R`
and a prime ideal `p`, the localizations at `p` and at `p.map e` are isomorphic, and the
isomorphism sends `algebraMap r` to `algebraMap (e.symm r)`. -/
theorem atPrime_map_ringEquiv {R : Type*} [CommRing R] (e : R ≃+* R) (p : Ideal R)
    [p.IsPrime] [(Ideal.map (e : R →+* R) p).IsPrime] :
    ∃ φ : Localization.AtPrime (Ideal.map (e : R →+* R) p) ≃+* Localization.AtPrime p,
      ∀ x : R, φ (algebraMap R (Localization.AtPrime (Ideal.map (e : R →+* R) p)) x)
        = algebraMap R (Localization.AtPrime p) (e.symm x) := by
  have hM : Submonoid.map e.symm.toMonoidHom (Ideal.primeCompl (Ideal.map (e : R →+* R) p))
      = Ideal.primeCompl p := by
    show Submonoid.map (e.symm : R ≃+* R) (Ideal.primeCompl (Ideal.map (e : R →+* R) p))
      = Ideal.primeCompl p
    ext x
    rw [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨y, hy, hyx⟩ hx
      exact hy ((Ideal.symm_apply_mem_of_equiv_iff (f := e) (I := p) (y := y)).mp
        (by rw [hyx]; exact hx))
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      intro hm
      exact hx (by simpa using
        (Ideal.symm_apply_mem_of_equiv_iff (f := e) (I := p) (y := e x)).mpr hm)
  refine ⟨IsLocalization.ringEquivOfRingEquiv _ _ (e.symm) hM, fun x => ?_⟩
  exact IsLocalization.ringEquivOfRingEquiv_eq hM x

/-- `primLen` (the length of the local ring `(R/I)_p`, `DefsMult.lean`) is invariant under a ring
automorphism: for `e : R ≃+* R`, `I' = I.map e`, `p' = p.map e` the rings `R/I` and `R/I'` are
isomorphic and this iso carries `p` to `p'`, so the two localizations at the corresponding primes
are isomorphic and the lengths of the localized quotients agree. -/
theorem primLen_map_ringEquiv {R : Type*} [CommRing R] (e : R ≃+* R) (I p : Ideal R) :
    primLen (Ideal.map (e : R →+* R) I) (Ideal.map (e : R →+* R) p) = primLen I p := by
  classical
  have hker : RingHom.ker (e : R →+* R) ≤ p := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hx' : x = 0 := e.injective (by simpa using hx)
    rw [hx']; exact p.zero_mem
  have hcomap : Ideal.comap (e : R →+* R) (Ideal.map (e : R →+* R) p) = p := by
    rw [Ideal.comap_map_of_surjective' (f := (e : R →+* R)) e.surjective p, sup_eq_left.mpr hker]
  by_cases hp : p.IsPrime
  · haveI : p.IsPrime := hp
    have hp' : (Ideal.map (e : R →+* R) p).IsPrime :=
      Ideal.map_isPrime_of_surjective (f := (e : R →+* R)) e.surjective hker
    haveI : (Ideal.map (e : R →+* R) p).IsPrime := hp'
    rw [primLen, primLen, dif_pos hp', dif_pos hp]
    obtain ⟨φ, hφ⟩ := atPrime_map_ringEquiv (R := R) e p
    have hcomp : (φ : Localization.AtPrime (Ideal.map (e : R →+* R) p) →+*
          Localization.AtPrime p).comp
        (algebraMap R (Localization.AtPrime (Ideal.map (e : R →+* R) p)))
        = (algebraMap R (Localization.AtPrime p)).comp (e.symm : R →+* R) := by
      ext x
      simp only [RingHom.comp_apply]
      exact hφ x
    have hideal : Ideal.map (φ : Localization.AtPrime (Ideal.map (e : R →+* R) p) →+*
          Localization.AtPrime p)
        (Ideal.map (algebraMap R (Localization.AtPrime (Ideal.map (e : R →+* R) p)))
          (Ideal.map (e : R →+* R) I))
        = Ideal.map (algebraMap R (Localization.AtPrime p)) I := by
      rw [Ideal.map_map, hcomp, ← Ideal.map_map, Ideal.map_of_equiv e]
    exact moduleLength_quotient_ringEquiv φ _ _ hideal.symm
  · have hp' : ¬ (Ideal.map (e : R →+* R) p).IsPrime := by
      intro h
      haveI := h
      have h2 := Ideal.comap_isPrime (f := (e : R →+* R)) (Ideal.map (e : R →+* R) p)
      rw [hcomap] at h2
      exact hp h2
    rw [primLen, primLen, dif_neg hp', dif_neg hp]

end Work.BW

end

/- SOURCE: Submission.Work.BW.coset_length -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW block B, phase-4 fix). Your node is `coset_length`. Definitions: Submission.Work.BW.DefsB. PHASE4_FIXES.md below gives the verdicts and the proof routes (the coset_minimalPrime full proof via mem_of_vanish_ZG plus the helpers; coset_length = wuestholz_length transported by τ_σ, applied directly with no ρ case split). Import siblings; do not reprove them. If a previous owner's partial file exists at ~/snapshots/bw-coset-0927/<name>.lean, you may reuse it (its statement lacked hdeg).

===== PHASE4_FIXES.md =====
# Phase 4: verdicts on the owners' bw3 defect reports (2026-09-27)

**Summary.** None of the four reports shows a false statement. They do expose one real gap of
mine: `coset_minimalPrime` and `coset_length` lack `hdeg`. That fix only adds a hypothesis. I also
add 5 helper nodes that fill routing gaps in `stab_step`, `coset_minimalPrime` and `coset_length`.

**Sources.**
* The live statements in 3.144 `Submission/Work/BW/*.lean`.
* The probes in `probes/0927-1905/`.

**Owners** (from `enqueue.py --status`):

| probe | node |
|---|---|
| H183 | `coset_length` |
| H185 | `coset_minimalPrime` |
| H186 | `mem_of_vanish_ZG` |
| H187 | `stab_step` |

**Elaboration check.** `bw3/fix/*.lean` was tested on 3.144 against `import Submission.Work.BW.DefsB`,

errors, and no name clashes with the workspace.

## Verdicts

### H187 on `hset_zero_cosets`: "covers H_V(0) by stabG, not by a finite-index G′"

**As designed, not a defect.**
* The statement and its doc comment agree: both say "cosets of the stabiliser".
* The finite-index `G'` enters through `closedSub_structure`. The design already had `stab_step`
  combine the two covers.
* The live file is being proved along exactly that line (`hsc_*` aux, the `Φ g` minimal-prime
  argument).

**To make it explicit** I added **`hset_zero_subcosets`**, which composes the two covers
(0.2–0.4k).

### H187 on `coset_length`: "states `primLen J (cosetIdeal σ)` but `wuestholz_length` is about `primLen J (subIdeal)`"

**As designed, not a defect.**
* `coset_length` is the translate of `wuestholz_length` by the ring automorphism `τ_σ`. H183's child
  `primLen_ringEquiv` is exactly that transport step.
* `τ_σ` carries `cosetIdeal σ = τ_{σ⁻¹}(I(G'))` to `I(G')` and `J'` to `τ_σ J'`. It preserves
  `primLen` and minimal primes, and it commutes with `applyH`.

### H187 on `refined_bezout`: "`primLen.toNat` vs `ℕ`"

**A real gap for `stab_step`, but not a false statement.**
* `stab_step` needs `C ≤ primLen` in `ℕ∞` to give `C ≤ primLen.toNat`. That requires
  `primLen ≠ ⊤` at minimal primes. It is true: the localisation at a minimal prime is Artinian.
* **Fix: new node `primLen_ne_top`** (0.4–0.8k).

### H187: "MeetsG / MultiHom hypotheses unused, an unmotivated inequality"

**Not a defect.** Every such hypothesis is used:
* `hset_zero_cosets`:
  * `MeetsG 𝔓` makes each translate `τ_{g⁻¹}𝔓` pass through `G`, so that `rayDim_lt_of_lt` and
    `hmax` apply;
  * `MultiHom I` makes the minimal primes multihomogeneous.
* `coset_*`: `MultiHom 𝔓` and `MeetsG 𝔓` are exactly the hypotheses of `mem_of_vanish_ZG`.

`stab_step` has no `MultiHom` hypothesis. Its `MeetsG` feeds `hset_zero_cosets` and the
`dim G' ≤ dim 𝔓` step: pick `v ∈ ZG 𝔓`, then `v ⋆ G' ⊆ V`.

### H186 on `mem_of_vanish_ZG`: "a cone point of Z(𝔓) scaled by arbitrary λ lands back in ZG 𝔓"

**The statement is true (the owner agrees). The route claim is false only in its literal
"arbitrary λ" form.**
* **What is true and needed.** Take `𝔓` multihomogeneous and a cone point `x ∈ Z(𝔓)` with `OnG x`.
  Scale **factor by factor** by the **nonzero** `λ_i = x(i,0)⁻¹`. Each multihomogeneous component
  `G_d` of an element of `𝔓` satisfies `G_d(λx) = λ^d G_d(x) = 0`. So `λx = conePt y` with
  `y_i = x(i,1)/x(i,0) ≠ 0`, and `y ∈ ZG 𝔓`.
* **What is false.** With `λ_i = 0` the scaled point leaves `G`. With different scalars on the two
  coordinates of one `P¹` factor, the claim fails: take `𝔓 = (X₀₁ − X₀₀)` and scale only `X₀₁`.
* Points with `¬OnG x` are killed by `Π = X₀₀∏X_{i0}X_{i1}`.

**No statement change.** Advice: scale by the specific `x(i,0)⁻¹` per factor.

### H185 on `coset_minimalPrime`: "the isolation claim is false; Zariski density of ZG 𝔓 in Z(𝔓) is needed"

**The isolation claim is true. The density it needs is exactly `mem_of_vanish_ZG`**
(`𝔓 = I(ZG 𝔓)` for a multihomogeneous prime through `G`).

Proof. Take a prime `q` with `J' ≤ q ≤ cosetIdeal σ`.
1. Choose a minimal prime `p` of `J'` with `p ≤ q`. It is multihomogeneous and passes through `G`.
2. `ZG p ⊆ Z_G(J') ⊆ H_V(0)`, by **`ZG_bigGen_sub_Hset`** (new; this is where `mem_of_vanish_ZG`
   enters). `H_V(0)` lies in `⋃_k f_k G'` by `hcov`.
3. Suppose `p` contains no `cosetIdeal f_k`. Pick multihomogeneous `F_k ∈ cosetIdeal f_k \ p`. Then
   `∏F_k` vanishes on the cone points over `ZG p`, so `∏F_k ∈ p` by `mem_of_vanish_ZG`. This
   contradicts primality.
4. Hence `cosetIdeal f_k ≤ p ≤ cosetIdeal σ` for some `k`. So `σG'` lies in the zero set in `G` of
   `cosetIdeal f_k`, which is `f_k G'` by **`InSub_of_subIdeal`** (new: cosets are closed in `G`).
   So `σG' = f_kG'`, and `p = q = cosetIdeal σ`.
5. `J' ≤ cosetIdeal σ` uses **`gmul_mem_ZG_of_stab`** (new: `V ⋆ G_V = V`) and `σ ∈ H_V(0)`.

**The real defect found here is mine.** The route applies `mem_of_vanish_ZG` to `τ_y Q`, which
must be multihomogeneous. `homog D P` is multihomogeneous only when `degreeOf i P ≤ D i`, and
`coset_minimalPrime` did not assume that. **Fix: add `hdeg`.**
* This only adds a hypothesis, so any partial proof stays valid.
* `stab_step` has `hdeg` and passes it on.
* I found no counterexample to the old statement. The fix is needed for the route, not for truth.

### H183 on `coset_length`: "the general 0<ρ<N case needs `wuestholz_length` to fire, which needs cosetIdeal minimal over J′"

**Not a defect.** Minimality is the hypothesis `hmin` of `coset_length`, which `coset_minimalPrime`
supplies in `stab_step`. No case split on `ρ` is needed. Transport by `τ_σ` and apply
`wuestholz_length` directly:
* `hJ`: the automorphism `τ_σ` maps `minimalPrimes J'` to `minimalPrimes (τ_σ J')`, and
  `τ_σ(cosetIdeal σ) = subIdeal`.
* `hT`:
  1. On a generator, `applyH t (τ_σ τ_v Q) = τ_{σv}(δ^t Q)`. It vanishes at `conePt u` for
     `u ∈ G'`, because `v u ∈ ZG 𝔓` (`gmul_mem_ZG_of_stab`) and `σ ∈ H_V(T)`. Being
     multihomogeneous (**needs `hdeg`**), it lies in `subIdeal`.
  2. Pass to the span with `vanish_span` (`g = gone`, `𝔓 := subIdeal`).

**Fix: add `hdeg`** (same reason and same remarks as for `coset_minimalPrime`).

## Does §5.1 still assemble `zero_estimate_stepwise`?

**Yes.** The statement of `zero_estimate_stepwise` and those of `stab_step`, `chain_first_stable`,
`hset_contains_steps`, `hset_zero_cosets`, `wuestholz_length` and `mem_of_vanish_ZG` are unchanged.
In `stab_step`:
1. **`G'`:** `stab_closedSub` and `closedSub_structure` give `G'` and the cover `Fg`.
2. **Covering `H_V(0)`:** `hset_zero_cosets` gives the cover `Fs`; `hset_zero_subcosets` composes
   the two into the `hcov` input.
3. **Step points:** `hset_contains_steps` puts `ptTheta θ s ∈ H_V(T) ⊆ H_V(0)` for `s ≤ S`.
4. **Per coset class** (with `hdeg`):
   * `coset_minimalPrime` shows `cosetIdeal σ` is a minimal prime of `J'`;
   * `coset_length` gives length `≥ C(T+ℓ,ℓ)`;
   * `primLen_ne_top` converts that to `toNat`;
   * `rayHilb_transl` gives `rayDeg = rayDeg(subIdeal)`.
5. **Distinctness:** distinct classes of `{0..S}γ` mod `G'` give distinct coset ideals (by
   `InSub_of_subIdeal`), `cardMod` of them in all.
6. **Bound:** `refined_bezout` on `bigGen` (in `homPiece (fsD D)` by `derH_basic`/`transl_basic`),
   restricted to this subfamily, plus `rayDeg_bot`.
7. **Dimension:** `dim G' ≤ dim 𝔓` from `v ⋆ G' ⊆ V`, `rayHilb` monotonicity and `rayHilb_transl`.

## Node actions for the lead

**Re-dispatch** (add the hypothesis in place; existing partial proofs stay valid):
* `coset_minimalPrime`: adds `(hdeg : ∀ i, P.degreeOf i ≤ D i)` after `P`.
* `coset_length`: adds the same.

**New nodes** (dispatch; each is small):

| node | size (k lines) | serves |
|---|---|---|
| `primLen_ne_top` | 0.4–0.8 | `stab_step` |
| `hset_zero_subcosets` | 0.2–0.4 | `stab_step` |
| `InSub_of_subIdeal` | 0.5–1 | `coset_minimalPrime`, `stab_step` |
| `gmul_mem_ZG_of_stab` | 0.2–0.4 | `coset_minimalPrime`, `coset_length` |
| `ZG_bigGen_sub_Hset` | 0.5–0.8 | `coset_minimalPrime` |

**Unchanged:** `hset_zero_cosets`, `mem_of_vanish_ZG`, `stab_step`, `wuestholz_length`,
`refined_bezout`, `zero_estimate_stepwise`.
-/

namespace Work.BW


open MvPolynomial (C X)

variable {N : ℕ}

/-- `transl σ` is a ring automorphism of the homogeneous coordinate ring when `σ ∈ G`
(it has the two-sided inverse `transl (σ⁻¹)`). -/
noncomputable def tauEquiv (σ : Fin (N + 1) → ℂ) (hσ : InG σ) : MR N ≃+* MR N :=
  RingEquiv.ofBijective (transl σ : MR N →+* MR N)
    ⟨Function.LeftInverse.injective (fun F => hsc_transl_inv hσ F), hsc_transl_surj hσ⟩

lemma tauEquiv_apply (σ : Fin (N + 1) → ℂ) (hσ : InG σ) (F : MR N) :
    tauEquiv σ hσ F = transl σ F := rfl

lemma map_tauEquiv (σ : Fin (N + 1) → ℂ) (hσ : InG σ) (I : Ideal (MR N)) :
    Ideal.map ((tauEquiv σ hσ : MR N ≃+* MR N) : MR N →+* MR N) I = Ideal.map (transl σ) I := by
  congr 1


/-! ### The pieces of `derH_basic` used here

`derH_basic` (owned by a sibling node) collects the multidegree calculus of `applyH`.  Until that
module is available the three facts needed below are reproduced here privately: `applyH` preserves
every multidegree piece, `transl` commutes with `applyH`, and (from the sibling modules
`derH_transl` and `homog_basic`, which are imported) `derH` commutes with `transl` and `homog` lands
in the expected piece. -/

section DerHPieces

variable {N : ℕ}

private lemma bwLocal772_weight_single_add_sub_single {u v : Fin (N + 1) × Fin 2}
    (huv : mdeg N u = mdeg N v) (m : (Fin (N + 1) × Fin 2) →₀ ℕ) (hmv : m v ≠ 0) :
    Finsupp.weight (mdeg N) (Finsupp.single u 1 + (m - Finsupp.single v 1)) =
      Finsupp.weight (mdeg N) m := by
  have h1 := Finsupp.weight_sub_single_add (w := mdeg N) hmv
  calc Finsupp.weight (mdeg N) (Finsupp.single u 1 + (m - Finsupp.single v 1))
      = Finsupp.weight (mdeg N) (Finsupp.single u 1) +
          Finsupp.weight (mdeg N) (m - Finsupp.single v 1) := map_add _ _ _
    _ = mdeg N u + Finsupp.weight (mdeg N) (m - Finsupp.single v 1) := by
        rw [Finsupp.weight_single, one_smul]
    _ = mdeg N v + Finsupp.weight (mdeg N) (m - Finsupp.single v 1) := by rw [huv]
    _ = Finsupp.weight (mdeg N) (m - Finsupp.single v 1) + mdeg N v := add_comm _ _
    _ = Finsupp.weight (mdeg N) m := h1

private lemma bwLocal772_X_mul_pderiv_monomial (u v : Fin (N + 1) × Fin 2)
    (m : (Fin (N + 1) × Fin 2) →₀ ℕ) (a : ℂ) :
    (MvPolynomial.X u : MR N) * MvPolynomial.pderiv v (MvPolynomial.monomial m a) =
      MvPolynomial.monomial (Finsupp.single u 1 + (m - Finsupp.single v 1)) (a * (m v : ℂ)) := by
  rw [MvPolynomial.pderiv_monomial, ← pow_one (MvPolynomial.X u), MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul]
  simp

private lemma bwLocal772_X_mul_pderiv_mem {u v : Fin (N + 1) × Fin 2} (huv : mdeg N u = mdeg N v)
    {d : Fin (N + 1) →₀ ℕ} {F : MR N} (hF : F ∈ homPiece N d) :
    MvPolynomial.X u * MvPolynomial.pderiv v F ∈ homPiece N d := by
  have hF' : F ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d := hF
  show MvPolynomial.X u * MvPolynomial.pderiv v F ∈
    MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
      AddMonoidAlgebra.supported_eq_span_single] at hF'
  refine Submodule.span_induction (p := fun x _ =>
    MvPolynomial.X u * MvPolynomial.pderiv v x ∈
      MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d) ?_ ?_ ?_ ?_ hF'
  · rintro x ⟨m, hm, rfl⟩
    change MvPolynomial.X u * MvPolynomial.pderiv v (MvPolynomial.monomial m 1) ∈
      MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d
    rw [bwLocal772_X_mul_pderiv_monomial]
    by_cases h : m v = 0
    · rw [h]; simp
    · rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      refine MvPolynomial.isWeightedHomogeneous_monomial (mdeg N) _ _ ?_
      rw [bwLocal772_weight_single_add_sub_single huv m h, hm]
  · simp
  · intro x y _ _ hp hq
    rw [map_add, mul_add]
    exact add_mem hp hq
  · intro a x _ hp
    rw [Derivation.map_smul, mul_smul_comm]
    exact Submodule.smul_mem _ _ hp

private lemma bwLocal772_C_mul_mem_homPiece {c : ℂ} {d : Fin (N + 1) →₀ ℕ} {G : MR N}
    (hG : G ∈ homPiece N d) : MvPolynomial.C c * G ∈ homPiece N d := by
  rw [MvPolynomial.C_mul']
  exact Submodule.smul_mem _ _ hG

private lemma bwLocal772_derH_mem_homPiece (w : Fin (N + 1) → ℂ) {d : Fin (N + 1) →₀ ℕ} {F : MR N}
    (hF : F ∈ homPiece N d) : derH w F ∈ homPiece N d := by
  rw [derH]
  refine add_mem ?_ ?_
  · rw [mul_assoc]
    exact bwLocal772_C_mul_mem_homPiece (bwLocal772_X_mul_pderiv_mem (by rfl : mdeg N (0, 0) = mdeg N (0, 1)) hF)
  · refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_assoc]
    exact bwLocal772_C_mul_mem_homPiece
      (bwLocal772_X_mul_pderiv_mem (by rfl : mdeg N (i.succ, 1) = mdeg N (i.succ, 1)) hF)

private lemma bwLocal772_iterate_mem {α : Type*} {S : Set α} {f : α → α} (hf : ∀ x ∈ S, f x ∈ S) :
    ∀ (n : ℕ) (x : α), x ∈ S → (f^[n]) x ∈ S := by
  intro n
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih => intro x hx; rw [Function.iterate_succ_apply']; exact hf _ (ih x hx)

private lemma bwLocal772_foldr_mem {ι α : Type*} (L : List ι) (f : ι → α → α) (S : Set α)
    (hf : ∀ i ∈ L, ∀ x ∈ S, f i x ∈ S) (x : α) (hx : x ∈ S) :
    L.foldr (fun i Q => f i Q) x ∈ S := by
  induction L with
  | nil => simpa using hx
  | cons a L ih =>
    simp only [List.foldr_cons]
    exact hf a List.mem_cons_self _ (ih (fun i hi => hf i (List.mem_cons_of_mem a hi)))

/-- `applyH w t` preserves every multidegree piece. -/
private lemma bwLocal772_applyH_mem {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t : Fin q → ℕ)
    {d : Fin (N + 1) →₀ ℕ} {F : MR N} (hF : F ∈ homPiece N d) :
    applyH w t F ∈ homPiece N d := by
  rw [applyH]
  refine bwLocal772_foldr_mem (List.finRange q) (fun m Q => (derH (w m))^[t m] Q) (homPiece N d) ?_ F hF
  intro m _ x hx
  exact bwLocal772_iterate_mem (f := derH (w m)) (fun y hy => bwLocal772_derH_mem_homPiece (w m) hy) (t m) x hx

private lemma bwLocal772_iterate_transl (g w : Fin (N + 1) → ℂ) (n : ℕ) (F : MR N) :
    transl g (((derH w)^[n]) F) = ((derH w)^[n]) (transl g F) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derH_transl, ih]

private lemma bwLocal772_foldr_transl {ι : Type*} (L : List ι) (f : ι → MR N → MR N)
    (g : Fin (N + 1) → ℂ)
    (hf : ∀ i ∈ L, ∀ Q, transl g (f i Q) = f i (transl g Q)) (F : MR N) :
    transl g (L.foldr (fun i Q => f i Q) F) = L.foldr (fun i Q => f i Q) (transl g F) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldr_cons]
    rw [hf a List.mem_cons_self]
    rw [ih (fun i hi => hf i (List.mem_cons_of_mem a hi))]

/-- `transl g` commutes with `applyH w t`. -/
private lemma bwLocal772_applyH_transl {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (g : Fin (N + 1) → ℂ)
    (t : Fin q → ℕ) (F : MR N) :
    transl g (applyH w t F) = applyH w t (transl g F) := by
  rw [applyH, applyH]
  exact bwLocal772_foldr_transl (List.finRange q) (fun m Q => (derH (w m))^[t m] Q) g
    (fun m _ Q => bwLocal772_iterate_transl g (w m) (t m) Q) F

end DerHPieces

/-- `transl σ` maps a prime ideal to a prime ideal (its kernel is trivial). -/
lemma isPrime_map_transl (σ : Fin (N + 1) → ℂ) (hσ : InG σ) {p : Ideal (MR N)}
    (hp : p.IsPrime) : (Ideal.map (transl σ) p).IsPrime := by
  haveI := hp
  refine Ideal.map_isPrime_of_surjective (f := (transl σ : MR N →+* MR N))
    (hsc_transl_surj hσ) ?_
  intro x hx
  have hx' : transl σ x = 0 := by
    rw [← RingHom.coe_coe (transl σ)]
    exact RingHom.mem_ker.mp hx
  have h0 : x = 0 := by rw [← hsc_transl_inv hσ x, hx', map_zero]
  rw [h0]
  exact p.zero_mem

/-- `transl σ` carries the coset ideal `τ_{σ⁻¹}I(G')` back to `I(G')`. -/
lemma transl_map_cosetIdeal {N ρ : ℕ} (σ : Fin (N + 1) → ℂ) (hσ : InG σ) (ε : Bool)
    (M : Fin ρ → Fin N → ℤ) :
    Ideal.map (transl σ) (cosetIdeal σ ε M) = subIdeal N ρ ε M := by
  rw [cosetIdeal]
  exact hsc_map_transl_map_ginv hσ (subIdeal N ρ ε M)



/-- One generator step of `coset_length`: for `v ∈ ZG 𝔓` and `sγ`-translate of `δ^{t'}P^h`, the
translated derivative `δ^t (τ_σ τ_v τ_{sγ} δ^{t'}P^h)`, `|t| ≤ T`, is multihomogeneous of
multidegree `D` and vanishes on `G'`, hence lies in `I(G') = subIdeal`. -/
private lemma bwLocal772_step_gen {N q ρ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A B T : ℕ) (𝔓 : Ideal (MR N)) (ε : Bool) (M : Fin ρ → Fin N → ℤ)
    (hsub : subSet N ρ ε M ⊆ stabG 𝔓) (σ : Fin (N + 1) → ℂ) (hσG : InG σ)
    (hσH : ∀ F ∈ chainIdeal w θ D P A B, ∀ t : Fin q → ℕ, ∑ k, t k ≤ T →
      transl σ (applyH w t F) ∈ 𝔓)
    (s : ℕ) (hs : s ≤ A) (t' : Fin q → ℕ) (ht' : ∑ k, t' k ≤ B)
    (v : Fin (N + 1) → ℂ) (hv : v ∈ ZG 𝔓) (t : Fin q → ℕ) (ht : ∑ k, t k ≤ T) :
    transl σ (applyH w t (transl v (transl (ptTheta θ s) (applyH w t' (homog D P))))) ∈
      subIdeal N ρ ε M := by
  set Q₀ : MR N := transl (ptTheta θ s) (applyH w t' (homog D P)) with hQ₀def
  have hQ₀mem : Q₀ ∈ homPiece N (fsD D) := by
    rw [hQ₀def]
    exact hsc_transl_homPiece (ptTheta θ s) (fsD D)
      (bwLocal772_applyH_mem w t' (homog_basic D P hdeg).1)
  have hQ₀I : Q₀ ∈ chainIdeal w θ D P A B := by
    rw [hQ₀def, chainIdeal]
    exact Ideal.subset_span ⟨s, t', hs, ht', rfl⟩
  have hH : transl σ (applyH w t Q₀) ∈ 𝔓 := hσH Q₀ hQ₀I t ht
  have hgoal : transl σ (applyH w t (transl v Q₀)) = transl v (transl σ (applyH w t Q₀)) := by
    calc transl σ (applyH w t (transl v Q₀))
        = applyH w t (transl σ (transl v Q₀)) := bwLocal772_applyH_transl w σ t (transl v Q₀)
      _ = applyH w t (transl (gmul σ v) Q₀) := by rw [hsc_transl_transl σ v Q₀]
      _ = transl (gmul σ v) (applyH w t Q₀) := (bwLocal772_applyH_transl w (gmul σ v) t Q₀).symm
      _ = transl (gmul v σ) (applyH w t Q₀) := by rw [hsc_gmul_comm σ v]
      _ = transl v (transl σ (applyH w t Q₀)) := (hsc_transl_transl v σ (applyH w t Q₀)).symm
  rw [hgoal, subIdeal]
  refine Ideal.subset_span ⟨⟨fsD D, ?_⟩, ?_⟩
  · exact hsc_transl_homPiece v (fsD D)
      (hsc_transl_homPiece σ (fsD D) (bwLocal772_applyH_mem w t hQ₀mem))
  · intro y hy
    rw [hsc_eval_transl v (conePt N y) (transl σ (applyH w t Q₀)), hsc_coneAct_conePt v y]
    exact (gmul_mem_ZG_of_stab 𝔓 v y hv (hsub hy)).2 (transl σ (applyH w t Q₀)) hH

/-- Transport of `primLen` along `transl σ` (instance of `primLen_map_ringEquiv`). -/
private lemma bwLocal772_primLen_map_transl {N : ℕ} (σ : Fin (N + 1) → ℂ) (hσ : InG σ) (I p : Ideal (MR N)) :
    primLen (Ideal.map (transl σ) I) (Ideal.map (transl σ) p) = primLen I p := by
  have h := primLen_map_ringEquiv (tauEquiv σ hσ) I p
  rw [map_tauEquiv σ hσ I, map_tauEquiv σ hσ p] at h
  exact h

/-- §5.1(c), multiplicity. For `σ ∈ H_V(T)`, `J'` has length `≥ C(T + ℓ, ℓ)` at `cosetIdeal σ`:
translate by `τ_σ` (a ring automorphism commuting with `δ^t`, preserving `primLen`), check
`δ^t (τ_σ J') ⊆ I(G')` for `|t| ≤ T` on generators (`V ⋆ G' = V`, `σ ∈ H_V(T)`) and spans
(`vanish_span`), then `wuestholz_length`. Size 0.6–1k.  Phase 4: `hdeg` added (the
generators `τ_v τ_{sγ} δ^t P^h` must be multihomogeneous for `mem_of_vanish_ZG` and for membership
in `subIdeal`/`cosetIdeal`); it is free at the only call site `stab_step`. -/
theorem coset_length {N q ρ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (hdeg : ∀ i, P.degreeOf i ≤ D i) (A B T : ℕ) (𝔓 : Ideal (MR N))
    (h𝔓 : 𝔓.IsPrime) (hH : MultiHom N 𝔓) (hG : MeetsG N 𝔓) (ε : Bool)
    (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) (hsub : subSet N ρ ε M ⊆ stabG 𝔓)
    (σ : Fin (N + 1) → ℂ) (hσ : σ ∈ Hset w 𝔓 (chainIdeal w θ D P A B) T)
    (hmin : cosetIdeal σ ε M ∈ (Ideal.span (bigGen w θ D P A B 𝔓)).minimalPrimes) :
    (((T + ellW w ε M).choose (ellW w ε M) : ℕ) : ℕ∞) ≤
      primLen (Ideal.span (bigGen w θ D P A B 𝔓)) (cosetIdeal σ ε M) :=
  by
  obtain ⟨hσG, hσH⟩ := hσ
  have hmap_coset : Ideal.map (transl σ) (cosetIdeal σ ε M) = subIdeal N ρ ε M :=
    transl_map_cosetIdeal σ hσG ε M
  have hgen : ∀ Q ∈ bigGen w θ D P A B 𝔓, ∀ t : Fin q → ℕ, (∑ k, t k) ≤ T →
      transl σ (applyH w t Q) ∈ subIdeal N ρ ε M := by
    rintro Q ⟨v, hv, Q₀, hQ₀, rfl⟩ t ht
    obtain ⟨s, t', hs, ht', rfl⟩ := hQ₀
    exact bwLocal772_step_gen w θ D P hdeg A B T 𝔓 ε M hsub σ hσG hσH s hs t' ht' v hv t ht
  have hvanish : ∀ F ∈ Ideal.span (bigGen w θ D P A B 𝔓), ∀ t : Fin q → ℕ, (∑ k, t k) ≤ T →
      transl σ (applyH w t F) ∈ subIdeal N ρ ε M :=
    vanish_span w σ T (subIdeal N ρ ε M) (bigGen w θ D P A B 𝔓) hgen
  have hT : ∀ F ∈ Ideal.map (transl σ) (Ideal.span (bigGen w θ D P A B 𝔓)), ∀ t : Fin q → ℕ,
      (∑ k, t k) ≤ T → applyH w t F ∈ subIdeal N ρ ε M := by
    intro F hF t ht
    obtain ⟨Q, hQ, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective (transl σ) (hsc_transl_surj hσG)).mp hF
    rw [← bwLocal772_applyH_transl w σ t Q]
    exact hvanish Q hQ t ht
  have hmin' : (Ideal.span (bigGen w θ D P A B 𝔓)).IsMinimalPrime (cosetIdeal σ ε M) := hmin
  have hJ : subIdeal N ρ ε M ∈
      (Ideal.map (transl σ) (Ideal.span (bigGen w θ D P A B 𝔓))).minimalPrimes := by
    rw [← hmap_coset]
    refine ⟨⟨isPrime_map_transl σ hσG hmin'.isPrime, Ideal.map_mono hmin'.le⟩, ?_⟩
    intro r hr hrle
    have hrc : (Ideal.comap (transl σ) r).IsPrime := by
      haveI := hr.1
      exact Ideal.IsPrime.comap (transl σ)
    have hJle : Ideal.span (bigGen w θ D P A B 𝔓) ≤ Ideal.comap (transl σ) r := by
      intro x hx
      exact hr.2 (Ideal.mem_map_of_mem (transl σ) hx)
    have hle : Ideal.comap (transl σ) r ≤ cosetIdeal σ ε M := by
      intro x hx
      have hx' : transl σ x ∈ r := hx
      have hx'' : transl σ x ∈ Ideal.map (transl σ) (cosetIdeal σ ε M) := hrle hx'
      rw [Ideal.mem_map_iff_of_surjective (transl σ) (hsc_transl_surj hσG)] at hx''
      obtain ⟨y, hy, hyx⟩ := hx''
      have hxy : x = y := by
        have h1 : transl (ginv σ) (transl σ x) = transl (ginv σ) (transl σ y) := by rw [hyx]
        rw [hsc_transl_inv hσG x, hsc_transl_inv hσG y] at h1
        exact h1
      rw [hxy]
      exact hy
    have hfin : cosetIdeal σ ε M ≤ Ideal.comap (transl σ) r := hmin'.le_of_le ⟨hrc, hJle⟩ hle
    calc Ideal.map (transl σ) (cosetIdeal σ ε M)
        ≤ Ideal.map (transl σ) (Ideal.comap (transl σ) r) := Ideal.map_mono hfin
      _ ≤ r := Ideal.map_comap_le
  have hwl := wuestholz_length w ε M hM
    (Ideal.map (transl σ) (Ideal.span (bigGen w θ D P A B 𝔓))) hJ T hT
  rw [← hmap_coset] at hwl
  rw [← bwLocal772_primLen_map_transl σ hσG (Ideal.span (bigGen w θ D P A B 𝔓)) (cosetIdeal σ ε M)]
  exact hwl

end Work.BW

end

/- SOURCE: Submission.Work.BW.hset_zero_cosets -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `hset_zero_cosets`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

===== DESIGN_B.md =====
# How `zero_estimate_stepwise` is split into nodes (phase 3, 2026-09-27)

**The statement of `zero_estimate_stepwise` does not change.** It matches the workspace text
byte for byte, and only its proof becomes an assembly.

## Files

* **Definitions.** New definitions are in `DefsB.lean` (no `sorry`). Install it as
  `Submission/Work/BW/DefsB.lean`, importing `Submission.Work.BW.DefsMult`, in `namespace Work.BW`.
* **Nodes.** There are 19 statement files. Each ends in `:= by sorry` and has no import or
  namespace lines.
* **What each node file holds.** Its doc comment gives the proof idea, the size in k lines, and
  the dependencies.

## Elaboration check

I ran one check on 3.144 with

* **Imports.** The file imported Mathlib, `DefsMult`, `subgroup_rayDeg`, `multiHom_assPrime`,
  `rayDeg_bot`, `rayHilb_poly`, `zeroest_defs` and `rayDeg_mono`.
* **Contents.** `DefsB`, then all 19 statements.
* **Result.** 19 `sorry` warnings, no errors, and no name clashes with those modules.
* **Not imported.** `refined_bezout` has no olean yet, and `rayDim_lt_of_lt`'s olean is stale.
  The statements here only name those two nodes in doc comments, so importing them is not needed.

## Key simplification

Philippon's operators `δ^x_g` (4.1–4.2) are defined here as polynomial maps. There are no
analytic functions and no "components meeting G" quotients.
* **`transl g`.** A graded `aeval` substitution:
  * `X₀₁ ↦ X₀₁ + g₀X₀₀`;
  * `X_{i1} ↦ gᵢX_{i1}`.
* **`derH w`.** A multidegree-preserving invariant derivation:
  * `w₀X₀₀∂_{X₀₁} + ∑ wᵢX_{i1}∂_{X_{i1}}`.
* **Consequences.**
  * Prop 4.3 becomes an exact identity: `δ^tδ^{t'} = δ^{t+t'}`, and `τ` commutes with `δ`.
  * Prop 4.4 is true by definition, since `Hset` is phrased as ideal membership in `𝔓`.
* **Point sets.** The step point sets are `{sγ : s ≤ S}`, so the chain ideals are explicit
  (`chainIdeal A B`).

## DAG and sizes (k lines, DeepSeek)

| node | deps | size |
|---|---|---|
| **B1** `transl_basic` | — | 0.6–1 |
| **B1** `derH_basic` | — | 1.5–2.5 |
| **B1** `vanish_span` | derH_basic | 0.8–1.5 |
| **B1** `rayHilb_transl` | transl_basic | 0.4–0.8 |
| **B1** `mem_of_vanish_ZG` | transl_basic | 0.8–1.5 |
| **B1** `rayPoly_ne_zero_of_meetsG` | rayHilb_poly | 0.3–0.6 |
| **B2** `closedSub_jordan` | (expPoly_zeros-style independence) | 1.5–2.5 |
| **B2** `closedSub_torus` | Mathlib `linearIndependent_monoidHom` | 0.8–1.5 |
| **B2** `closedSub_structure` | B2a, B2b, ratSpan_saturation | 1.5–2.5 |
| **B2** `stab_closedSub` | transl_basic | 1–2 |
| **B3** `subIdeal_isPrime` | multiHom_subIdeal | 1–1.5 |
| **B3** `wuestholz_length` | derH_basic, subIdeal_isPrime | 2.5–4 |
| **§5.1** `chain_first_stable` | B1, multiHom_assPrime, rayDim_lt_of_lt, rayDeg_bot | 1–2 |
| **§5.1** `hset_contains_steps` | B1 | 0.4–0.8 |
| **§5.1** `hset_zero_cosets` | rayHilb_transl, rayDim_lt_of_lt, rayPoly_ne_zero_of_meetsG, multiHom_assPrime | 1–1.5 |
| **§5.1** `coset_minimalPrime` | mem_of_vanish_ZG, subIdeal_isPrime, B1 | 1.5–2.5 |
| **§5.1** `coset_length` | wuestholz_length, vanish_span, transl_basic | 0.6–1 |
| **§5.1** `stab_step` | all of the above in this table, refined_bezout, rayDeg_bot | 1.5–2.5 |
| **assembly** `zero_estimate_stepwise` | chain_first_stable, stab_step, subgroup_rayDeg | 0.6–1 |
| **total** | | **≈19–34k (central ≈25k)** |

**This is larger than the phase-2 estimate of 9–16k.** That estimate did not count the subgroup
classification B2, the cone Nullstellensatz step, or the §5.1 bookkeeping.

**Parallelism.**
* **Wave 1, can start now:** all of B1, B2 and B3, plus `hset_contains_steps`.
* **Wave 2:** `chain_first_stable`, `hset_zero_cosets`, `coset_minimalPrime` and `coset_length`.
* **Wave 3:** `stab_step`.
* **Wave 4:** the assembly.

## Notes for the owner (H32)

* **`pointwise_zero_dichotomy` / `expPoly_zeros` are not on this route.** `expPoly_zeros` (or its
  proof idea) is reusable in `closedSub_jordan`.
* **`B2` is split** into `closedSub_jordan`, `closedSub_torus` and `closedSub_structure`, with
  `stab_closedSub` separate. Each is ≤ 2.5k.
* **`hmax` hypotheses.** `stab_step` and `hset_zero_cosets` need "𝔓 is of maximal dimension among
  the minimal primes through `G`". `chain_first_stable` supplies it.
-/

namespace Work.BW

/-- §5.1(c), finiteness. If `𝔓` is a minimal prime of `I` through `G` of maximal dimension among
those, `H_V(0)` is covered by finitely many cosets of the stabiliser: for `g ∈ H_V(0)`,
`I ≤ τ_{g⁻¹} 𝔓`, which is a prime through `G` of the same `rayDim` (`rayHilb_transl`), hence a
minimal prime of `I` (`rayDim_lt_of_lt`, `rayPoly_ne_zero_of_meetsG`); minimal primes are finite
and `g, g'` giving the same prime differ by `stabG 𝔓`. Size 1–1.5k. -/
theorem hset_zero_cosets {N q : ℕ} (D : Fin (N + 1) → ℕ) (hD : ∀ i, 1 ≤ D i)
    (w : Fin q → Fin (N + 1) → ℂ) (I 𝔓 : Ideal (MR N)) (hI : MultiHom N I)
    (h𝔓 : 𝔓.IsPrime) (hmin : 𝔓 ∈ I.minimalPrimes) (hG : MeetsG N 𝔓)
    (hmax : ∀ p ∈ I.minimalPrimes, MeetsG N p → rayDim N (fsD D) p ≤ rayDim N (fsD D) 𝔓) :
    ∃ F : Finset (Fin (N + 1) → ℂ), Hset w 𝔓 I 0 ⊆ ⋃ f ∈ F, gmul f '' stabG 𝔓 := by
  classical
  have hD' : ∀ i, 1 ≤ fsD D i := fun i => by simpa [fsD] using hD i
  set Φ : (Fin (N + 1) → ℂ) → Ideal (MR N) := fun g => Ideal.map (transl (ginv g)) 𝔓 with hΦdef
  -- Step A: for `g ∈ H_V(0)`, `Φ g` is a minimal prime of `I` of maximal dimension.
  have hkey : ∀ g ∈ Hset w 𝔓 I 0, Φ g ∈ I.minimalPrimes := by
    intro g hg
    have hgG : InG g := hg.1
    have hginvG : InG (ginv g) := hsc_inG_ginv hgG
    have hle : I ≤ Φ g := by
      intro F hF
      have h1 : transl g F ∈ 𝔓 := hsc_Hset_transl_mem hg hF
      rw [← hsc_transl_inv hgG F]
      exact Ideal.mem_map_of_mem (transl (ginv g)) h1
    have hprime : (Φ g).IsPrime := hsc_map_ginv_isPrime hgG h𝔓
    have hmeets : MeetsG N (Φ g) := hsc_meetsG_map_ginv hgG hG
    have hhom : MultiHom N (Φ g) :=
      hsc_MultiHom_map_transl (hsc_multiHom_minimalPrimes hI hmin) hginvG
    have hdim : rayDim N (fsD D) (Φ g) = rayDim N (fsD D) 𝔓 :=
      (rayHilb_transl (fsD D) (ginv g) hginvG 𝔓).2.1
    refine ⟨⟨hprime, hle⟩, ?_⟩
    intro r hr hrle
    by_contra hnot
    haveI : r.IsPrime := hr.1
    obtain ⟨q, hqmem, hqle⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := r) hr.2
    have hqr : q ≤ Φ g := le_trans hqle hrle
    have hqlt : q < Φ g :=
      lt_of_le_of_ne hqr fun hcontra => hnot (hcontra ▸ hqle)
    have hqprime : q.IsPrime := hqmem.1.1
    have hqhom : MultiHom N q := hsc_multiHom_minimalPrimes hI hqmem
    have hqmeets : MeetsG N q := hsc_meetsG_mono hqr hmeets
    -- `Φ g` meets `G`, so its ray Hilbert function is `≥ 1` for all `t`, and its ray Hilbert
    -- polynomial (which exists by multigraded Hilbert–Samuel, `hsc_isRayPoly_of_multiHom`) is
    -- therefore not the zero polynomial.
    have hrayΦ : rayPoly N (fsD D) (Φ g) ≠ 0 := by
      obtain ⟨P, hP⟩ := hsc_isRayPoly_of_multiHom (fsD D) hD' (Φ g) hhom
      rw [rayPoly_eq hP]
      intro hP0
      obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hP
      have h1 : ((rayHilb N (fsD D) (Φ g) (max a 1) : ℕ) : ℚ) =
          P.eval ((max a 1 : ℕ) : ℚ) := ha _ (le_max_left _ _)
      rw [hP0] at h1
      simp at h1
      have h2 : 1 ≤ rayHilb N (fsD D) (Φ g) (max a 1) :=
        hsc_rayHilb_pos_of_meetsG (fsD D) (Φ g) hmeets _
      have h3 : (1 : ℚ) ≤ ((rayHilb N (fsD D) (Φ g) (max a 1) : ℕ) : ℚ) := by
        exact_mod_cast h2
      linarith
    have hlt := rayDim_lt_of_lt (fsD D) hD' q (Φ g) hqprime hprime hqhom hhom hqlt hrayΦ
    have hmaxq := hmax q hqmem hqmeets
    rw [hdim] at hlt
    omega
  -- Step B: finitely many representatives.
  have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing (MR N) I
  let rep : Ideal (MR N) → (Fin (N + 1) → ℂ) := fun p =>
    if h : ∃ g : Fin (N + 1) → ℂ, g ∈ Hset w 𝔓 I 0 ∧ Φ g = p then
      Classical.choose h else gone N
  have hrep : ∀ p (h : ∃ g : Fin (N + 1) → ℂ, g ∈ Hset w 𝔓 I 0 ∧ Φ g = p),
      rep p ∈ Hset w 𝔓 I 0 ∧ Φ (rep p) = p := by
    intro p h
    have hch : rep p = Classical.choose h := by
      show (if h' : ∃ g : Fin (N + 1) → ℂ, g ∈ Hset w 𝔓 I 0 ∧ Φ g = p then
          Classical.choose h' else gone N) = Classical.choose h
      rw [dif_pos h]
    rw [hch]
    exact Classical.choose_spec h
  refine ⟨hfin.toFinset.image rep, ?_⟩
  intro g hg
  have hgmin : Φ g ∈ I.minimalPrimes := hkey g hg
  have hex : ∃ g' : Fin (N + 1) → ℂ, g' ∈ Hset w 𝔓 I 0 ∧ Φ g' = Φ g := ⟨g, hg, rfl⟩
  have hspec := hrep (Φ g) hex
  refine Set.mem_iUnion.mpr ⟨rep (Φ g), Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.mpr ⟨Φ g, hfin.mem_toFinset.mpr hgmin, rfl⟩
  · exact hsc_mem_coset hspec.1.1 hg.1 hspec.2


end Work.BW

end

/- SOURCE: Submission.Work.BW.stab_step -/
section

-- (not needed at this node: `rayDeg_nonneg_aux` gives the nonnegativity of `rayDeg`)
-- (not needed at this node: `hmax` is a hypothesis of `stab_step`)
-- import Submission.Work.BW.rayDeg_mono
-- (not needed: `rayPoly_ne_zero_of_meetsG` imports it itself)

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW multiplicity block B: the split of zero_estimate_stepwise, requests/bw3). Your node is `stab_step`. Its doc comment gives the proof idea, size and dependencies; the design is below. Definitions: Submission.Work.BW.DefsB (imports DefsMult; lead-placed, do not edit). All 18 B-nodes are dispatched in parallel as Submission.Work.BW.<name>. Block-A nodes (rayHilb_poly, refined_bezout, subgroup_rayDeg, multiHom_assPrime, rayDeg_*) are live or proved. IMPORT siblings; never reprove them or restate them under another name. zero_estimate_stepwise (owner H32) is now the ASSEMBLY of these. If you believe your statement is false, give a concrete counterexample.

===== DESIGN_B.md =====
# How `zero_estimate_stepwise` is split into nodes (phase 3, 2026-09-27)

**The statement of `zero_estimate_stepwise` does not change.** It matches the workspace text
byte for byte, and only its proof becomes an assembly.

## Files

* **Definitions.** New definitions are in `DefsB.lean` (no `sorry`). Install it as
  `Submission/Work/BW/DefsB.lean`, importing `Submission.Work.BW.DefsMult`, in `namespace Work.BW`.
* **Nodes.** There are 19 statement files. Each ends in `:= by sorry` and has no import or
  namespace lines.
* **What each node file holds.** Its doc comment gives the proof idea, the size in k lines, and
  the dependencies.

## Elaboration check

I ran one check on 3.144 with

* **Imports.** The file imported Mathlib, `DefsMult`, `subgroup_rayDeg`, `multiHom_assPrime`,
  `rayDeg_bot`, `rayHilb_poly`, `zeroest_defs` and `rayDeg_mono`.
* **Contents.** `DefsB`, then all 19 statements.
* **Result.** 19 `sorry` warnings, no errors, and no name clashes with those modules.
* **Not imported.** `refined_bezout` has no olean yet, and `rayDim_lt_of_lt`'s olean is stale.
  The statements here only name those two nodes in doc comments, so importing them is not needed.

## Key simplification

Philippon's operators `δ^x_g` (4.1–4.2) are defined here as polynomial maps. There are no
analytic functions and no "components meeting G" quotients.
* **`transl g`.** A graded `aeval` substitution:
  * `X₀₁ ↦ X₀₁ + g₀X₀₀`;
  * `X_{i1} ↦ gᵢX_{i1}`.
* **`derH w`.** A multidegree-preserving invariant derivation:
  * `w₀X₀₀∂_{X₀₁} + ∑ wᵢX_{i1}∂_{X_{i1}}`.
* **Consequences.**
  * Prop 4.3 becomes an exact identity: `δ^tδ^{t'} = δ^{t+t'}`, and `τ` commutes with `δ`.
  * Prop 4.4 is true by definition, since `Hset` is phrased as ideal membership in `𝔓`.
* **Point sets.** The step point sets are `{sγ : s ≤ S}`, so the chain ideals are explicit
  (`chainIdeal A B`).

## DAG and sizes (k lines, DeepSeek)

| node | deps | size |
|---|---|---|
| **B1** `transl_basic` | — | 0.6–1 |
| **B1** `derH_basic` | — | 1.5–2.5 |
| **B1** `vanish_span` | derH_basic | 0.8–1.5 |
| **B1** `rayHilb_transl` | transl_basic | 0.4–0.8 |
| **B1** `mem_of_vanish_ZG` | transl_basic | 0.8–1.5 |
| **B1** `rayPoly_ne_zero_of_meetsG` | rayHilb_poly | 0.3–0.6 |
| **B2** `closedSub_jordan` | (expPoly_zeros-style independence) | 1.5–2.5 |
| **B2** `closedSub_torus` | Mathlib `linearIndependent_monoidHom` | 0.8–1.5 |
| **B2** `closedSub_structure` | B2a, B2b, ratSpan_saturation | 1.5–2.5 |
| **B2** `stab_closedSub` | transl_basic | 1–2 |
| **B3** `subIdeal_isPrime` | multiHom_subIdeal | 1–1.5 |
| **B3** `wuestholz_length` | derH_basic, subIdeal_isPrime | 2.5–4 |
| **§5.1** `chain_first_stable` | B1, multiHom_assPrime, rayDim_lt_of_lt, rayDeg_bot | 1–2 |
| **§5.1** `hset_contains_steps` | B1 | 0.4–0.8 |
| **§5.1** `hset_zero_cosets` | rayHilb_transl, rayDim_lt_of_lt, rayPoly_ne_zero_of_meetsG, multiHom_assPrime | 1–1.5 |
| **§5.1** `coset_minimalPrime` | mem_of_vanish_ZG, subIdeal_isPrime, B1 | 1.5–2.5 |
| **§5.1** `coset_length` | wuestholz_length, vanish_span, transl_basic | 0.6–1 |
| **§5.1** `stab_step` | all of the above in this table, refined_bezout, rayDeg_bot | 1.5–2.5 |
| **assembly** `zero_estimate_stepwise` | chain_first_stable, stab_step, subgroup_rayDeg | 0.6–1 |
| **total** | | **≈19–34k (central ≈25k)** |

**This is larger than the phase-2 estimate of 9–16k.** That estimate did not count the subgroup
classification B2, the cone Nullstellensatz step, or the §5.1 bookkeeping.

**Parallelism.**
* **Wave 1, can start now:** all of B1, B2 and B3, plus `hset_contains_steps`.
* **Wave 2:** `chain_first_stable`, `hset_zero_cosets`, `coset_minimalPrime` and `coset_length`.
* **Wave 3:** `stab_step`.
* **Wave 4:** the assembly.

## Notes for the owner (H32)

* **`pointwise_zero_dichotomy` / `expPoly_zeros` are not on this route.** `expPoly_zeros` (or its
  proof idea) is reusable in `closedSub_jordan`.
* **`B2` is split** into `closedSub_jordan`, `closedSub_torus` and `closedSub_structure`, with
  `stab_closedSub` separate. Each is ≤ 2.5k.
* **`hmax` hypotheses.** `stab_step` and `hset_zero_cosets` need "𝔓 is of maximal dimension among
  the minimal primes through `G`". `chain_first_stable` supplies it.
-/

namespace Work.BW

set_option maxHeartbeats 1000000




/-! ## Structural preliminaries for `stab_step`

These are the pieces of the §5.1 bookkeeping that are not already provided by the block-B
sibling nodes: the group law on `G = G_a × G_m^N`, the fact that `transl` by the neutral
element is the identity, monotonicity of the chain ideals and of the sets `H_V(t)`, and the
identification `Z(I(G')) ∩ G = G'` for the connected subgroup `G' = G_a^ε × ker 𝒵`.
-/

section GroupLaw

variable {N : ℕ}

theorem gmul_comm (a b : Fin (N + 1) → ℂ) : gmul a b = gmul b a := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp only [gmul, Fin.cons_zero]
    ring
  · intro i
    simp only [gmul, Fin.cons_succ]
    ring

theorem gmul_assoc (a b c : Fin (N + 1) → ℂ) :
    gmul (gmul a b) c = gmul a (gmul b c) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp only [gmul, Fin.cons_zero]
    ring
  · intro i
    simp only [gmul, Fin.cons_succ]
    ring

theorem gmul_gone_left (g : Fin (N + 1) → ℂ) : gmul (gone N) g = g := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [gmul, gone]
  · intro i
    simp [gmul, gone]

theorem gmul_gone_right (g : Fin (N + 1) → ℂ) : gmul g (gone N) = g := by
  rw [gmul_comm, gmul_gone_left]

theorem ginv_gone : ginv (gone N) = gone N := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [ginv, gone]
  · intro i
    simp [ginv, gone]

theorem gone_mem_InG : InG (gone N) := by
  intro i
  have h : gone N i.succ = (1 : ℂ) := by
    simpa [gone] using (Fin.cons_succ (0 : ℂ) (fun _ : Fin N => (1 : ℂ)) i)
  rw [h]
  exact one_ne_zero

theorem gone_mem_InSub (ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    InSub N ρ ε M (gone N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    exact rfl
  · intro i
    exact one_ne_zero
  · intro j
    exact Finset.prod_eq_one fun i _ => by simp [gone]

end GroupLaw

section TranslGone

variable {N : ℕ}

theorem transl_gone_apply (F : MR N) : transl (gone N) F = F := by
  have hX : ∀ v : Fin (N + 1) × Fin 2,
      transl (gone N) (MvPolynomial.X v) = MvPolynomial.X v := by
    intro v
    obtain ⟨i, j⟩ := v
    rw [transl, MvPolynomial.aeval_X]
    fin_cases j
    · simp
    · refine Fin.cases ?_ ?_ i
      · simp [gone]
      · intro k
        simp [gone]
  have h : transl (gone N) = AlgHom.id ℂ (MR N) :=
    MvPolynomial.algHom_ext fun v => by simpa [AlgHom.id_apply] using hX v
  rw [h]
  rfl

end TranslGone

section Mono

variable {N q : ℕ}

theorem chainGen_mono (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) {A B A' B' : ℕ}
    (hA : A ≤ A') (hB : B ≤ B') :
    chainGen w θ D P A B ⊆ chainGen w θ D P A' B' := by
  rintro F ⟨s, t, hs, ht, rfl⟩
  exact ⟨s, t, le_trans hs hA, le_trans ht hB, rfl⟩

theorem chainIdeal_mono (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) {A B A' B' : ℕ}
    (hA : A ≤ A') (hB : B ≤ B') :
    chainIdeal w θ D P A B ≤ chainIdeal w θ D P A' B' :=
  Ideal.span_le.mpr fun F hF => Ideal.subset_span (chainGen_mono w θ D P hA hB hF)

theorem Hset_mono (w : Fin q → Fin (N + 1) → ℂ) (𝔓 I : Ideal (MR N)) {t t' : ℕ}
    (h : t' ≤ t) : Hset w 𝔓 I t ⊆ Hset w 𝔓 I t' := by
  rintro g ⟨hg, hcond⟩
  exact ⟨hg, fun F hF t'' ht'' => hcond F hF t'' (le_trans ht'' h)⟩

end Mono



section HsetFacts

variable {N q : ℕ}

theorem gone_mem_hset (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (A B S T : ℕ)
    (𝔓 : Ideal (MR N)) (h2 : chainIdeal w θ D P (A + S) (B + T) ≤ 𝔓) :
    gone N ∈ Hset w 𝔓 (chainIdeal w θ D P A B) T := by
  refine ⟨gone_mem_InG, ?_⟩
  intro F hF t ht
  have hv : transl (gone N) (applyH w t F) ∈ 𝔓 :=
    vanish_span w (gone N) T 𝔓 (chainGen w θ D P A B) ?_ F hF t ht
  · simpa [transl_gone_apply] using hv
  intro F₀ hF₀ t₀ ht₀
  obtain ⟨s'', t'', hs'', ht'', rfl⟩ := hF₀
  rw [transl_gone_apply]
  rw [← (derH_basic w).2.2.1 (ptTheta θ s'') t₀ (applyH w t'' (homog D P))]
  rw [(derH_basic w).2.1 t₀ t'' (homog D P)]
  refine h2 (Ideal.subset_span ⟨s'', t₀ + t'', by omega, ?_, rfl⟩)
  have hsum : (∑ k, (t₀ + t'') k) = (∑ k, t₀ k) + (∑ k, t'' k) := Finset.sum_add_distrib
  omega

theorem ptTheta_mem_hset_zero (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (hθ : ∀ i, θ i ≠ 0) (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ)
    (A B S T : ℕ) (𝔓 : Ideal (MR N))
    (h2 : chainIdeal w θ D P (A + S) (B + T) ≤ 𝔓) :
    ∀ s, s ≤ S → ptTheta θ s ∈ Hset w 𝔓 (chainIdeal w θ D P A B) 0 :=
  fun s hs => Hset_mono w 𝔓 _ (Nat.zero_le T)
    (hset_contains_steps w θ hθ D P A B S T 𝔓 h2 s hs)

theorem ptTheta_mem_InG {N : ℕ} (θ : Fin N → ℂ) (hθ : ∀ i, θ i ≠ 0) (s : ℕ) :
    InG (ptTheta θ s) := by
  intro i
  rw [ptTheta, Fin.cons_succ]
  exact pow_ne_zero _ (hθ i)

end HsetFacts

section MultiHomFacts

variable {N q : ℕ}

theorem multiHom_chainIdeal (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ)
    (D : Fin (N + 1) → ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) (A B : ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) :
    MultiHom N (chainIdeal w θ D P A B) := by
  letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) :=
    MvPolynomial.weightedGradedAlgebra ℂ (mdeg N)
  have hgen : ∀ x ∈ chainGen w θ D P A B,
      SetLike.IsHomogeneousElem (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) x := by
    rintro x ⟨s, t, hs, ht, rfl⟩
    exact ⟨fsD D, (transl_basic (ptTheta θ s) (gone N)).2.2.2.1 (fsD D) _
      ((derH_basic w).1 t (fsD D) (homog D P) (homog_basic D P hdeg).1)⟩
  have hI : (chainIdeal w θ D P A B).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) :=
    Ideal.homogeneous_span (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) _ hgen
  intro p hp d
  exact (MvPolynomial.mem_iff_weightedHomogeneousComponent_mem ℂ (mdeg N) hI p).mp hp d

theorem multiHom_minimalPrimes {N : ℕ} {I : Ideal (MR N)} (hI : MultiHom N I)
    {p : Ideal (MR N)} (hp : p ∈ I.minimalPrimes) : MultiHom N p := by
  have hann : Module.annihilator (MR N) ((MR N) ⧸ I) = I := Ideal.annihilator_quotient
  have hassoc : p ∈ associatedPrimes (MR N) ((MR N) ⧸ I) := by
    have h := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
      (MR N) ((MR N) ⧸ I)
    rw [hann] at h
    exact h hp
  exact multiHom_assPrime I hI p hassoc

end MultiHomFacts


section BasicGroupLemmas

variable {N : ℕ}

theorem ginv_InG {g : Fin (N + 1) → ℂ} (hg : InG g) : InG (ginv g) := by
  intro i
  rw [ginv, Fin.cons_succ]
  exact inv_ne_zero (hg i)

theorem gmul_ginv_self {g : Fin (N + 1) → ℂ} (hg : InG g) : gmul (ginv g) g = gone N := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [gmul, ginv, gone]
  · intro i
    have h := hg i
    simp [gmul, ginv, gone, h]

theorem gmul_mem_InG {a b : Fin (N + 1) → ℂ} (ha : InG a) (hb : InG b) : InG (gmul a b) := by
  intro i
  rw [gmul, Fin.cons_succ]
  exact mul_ne_zero (ha i) (hb i)

end BasicGroupLemmas

section CoverCombine

variable {N : ℕ}

/-- Two consecutive coset coverings compose. -/
theorem cover_combine (A B C : Set (Fin (N + 1) → ℂ))
    (F₁ F₂ : Finset (Fin (N + 1) → ℂ))
    (h₁ : A ⊆ ⋃ f ∈ F₁, gmul f '' B) (h₂ : B ⊆ ⋃ f ∈ F₂, gmul f '' C) :
    A ⊆ ⋃ f ∈ F₁.product F₂, gmul (gmul f.1 f.2) '' C := by
  intro a ha
  rcases Set.mem_iUnion.mp (h₁ ha) with ⟨f₁, hf₁mem⟩
  rcases Set.mem_iUnion.mp hf₁mem with ⟨hf₁, haB⟩
  rcases haB with ⟨b, hb, hfb⟩
  rcases Set.mem_iUnion.mp (h₂ hb) with ⟨f₂, hf₂mem⟩
  rcases Set.mem_iUnion.mp hf₂mem with ⟨hf₂, hbC⟩
  rcases hbC with ⟨c, hc, hfc⟩
  refine Set.mem_iUnion.mpr ⟨(f₁, f₂), Set.mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hf₁, hf₂⟩, ?_⟩⟩
  exact ⟨c, hc, by rw [gmul_assoc, hfc, hfb]⟩

end CoverCombine

section CosetIdealFacts

variable {N : ℕ}

theorem subIdeal_le_ptIdeal_gone (ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    subIdeal N ρ ε M ≤ ptIdeal N (conePt N (gone N)) := by
  rw [subIdeal, Ideal.span_le]
  rintro F ⟨⟨d, hd⟩, hvan⟩
  have h := hvan (gone N) (gone_mem_InSub ρ ε M)
  simpa [ptIdeal] using h

theorem rayDim_cosetIdeal (D : Fin (N + 1) →₀ ℕ) (σ : Fin (N + 1) → ℂ) (hσ : InG σ)
    (ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    rayDim N D (cosetIdeal σ ε M) = rayDim N D (subIdeal N ρ ε M) :=
  (rayHilb_transl D (ginv σ) (ginv_InG hσ) _).2.1

theorem rayDeg_cosetIdeal (D : Fin (N + 1) →₀ ℕ) (σ : Fin (N + 1) → ℂ) (hσ : InG σ)
    (ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    rayDeg N D (cosetIdeal σ ε M) = rayDeg N D (subIdeal N ρ ε M) :=
  (rayHilb_transl D (ginv σ) (ginv_InG hσ) _).2.2

/-- Every coset ideal is a prime through the cone over `G`. -/
theorem meetsG_cosetIdeal (ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ)
    (σ : Fin (N + 1) → ℂ) (hσ : InG σ) : MeetsG N (cosetIdeal σ ε M) := by
  refine ⟨conePt N σ, ⟨?_, ?_⟩, ?_⟩
  · simp [conePt]
  · intro i
    simpa [conePt] using hσ i
  · rw [cosetIdeal, Ideal.map_le_iff_le_comap]
    intro G hG
    have hG' : MvPolynomial.eval (conePt N (gone N)) G = 0 := by
      have h := subIdeal_le_ptIdeal_gone (N := N) ρ ε M hG
      simpa [ptIdeal] using h
    rw [Ideal.mem_comap]
    simp only [ptIdeal, RingHom.mem_ker]
    rw [(transl_basic (ginv σ) (gone N)).1 (conePt N σ) G,
      (transl_basic (ginv σ) (gone N)).2.1 σ, gmul_ginv_self hσ]
    exact hG'

end CosetIdealFacts


section ZGSubIdeal

variable {N : ℕ}

/-- The `G`-points of `Z(G')` are exactly the points of the closed subgroup `G'`. -/
theorem ZG_subIdeal_eq_InSub (N ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    ZG (subIdeal N ρ ε M) = InSub N ρ ε M := by
  ext v
  constructor
  · intro hv
    obtain ⟨hvG, hvanish⟩ := hv
    refine ⟨?_, hvG, ?_⟩
    · intro hε
      have hX : MvPolynomial.X (((0 : Fin (N + 1)), (1 : Fin 2))) ∈ subIdeal N ρ ε M := by
        refine Ideal.subset_span ⟨⟨Finsupp.single (0 : Fin (N + 1)) 1, ?_⟩, ?_⟩
        · rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
          exact MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) ((0 : Fin (N + 1)), (1 : Fin 2))
        · intro y hy
          have h := hy.1 hε
          simpa [conePt] using h
      have h0 := hvanish _ hX
      simpa [conePt] using h0
    · intro j
      obtain ⟨F, hFmem, hFval⟩ := charPoly_spec (N := N) ε M j
      have h0 := hvanish F hFmem
      rw [hFval v hvG] at h0
      have hne : (∏ i : Fin N, (v i.succ) ^ ((M j i).natAbs)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hvG i)
      have h1 : (∏ i : Fin N, (v i.succ) ^ (M j i)) - 1 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hne
        · exact h
      exact sub_eq_zero.mp h1
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, ?_⟩
    intro F hF
    have hle : subIdeal N ρ ε M ≤ ptIdeal N (conePt N v) := by
      rw [subIdeal, Ideal.span_le]
      rintro F ⟨⟨d, hd⟩, hvan⟩
      have := hvan v ⟨h1, h2, h3⟩
      simpa [ptIdeal] using this
    have := hle hF
    simpa [ptIdeal] using this

theorem meetsG_subIdeal (ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    MeetsG N (subIdeal N ρ ε M) :=
  ⟨conePt N (gone N), ⟨by simp [conePt], fun i => ⟨by simp [conePt], gone_mem_InG i⟩⟩,
    subIdeal_le_ptIdeal_gone ρ ε M⟩

/-- The stabiliser of `𝔓` acts on its `G`-points. -/
theorem mem_ZG_of_stab {𝔓 : Ideal (MR N)} {v : Fin (N + 1) → ℂ} (hv : v ∈ ZG 𝔓)
    {g : Fin (N + 1) → ℂ} (hg : g ∈ stabG 𝔓) : gmul v g ∈ ZG 𝔓 := by
  obtain ⟨hvG, hvanish⟩ := hv
  obtain ⟨hgG, hgmap⟩ := hg
  refine ⟨gmul_mem_InG hvG hgG, ?_⟩
  intro F hF
  rw [gmul_comm v g, ← (transl_basic g (gone N)).2.1 v]
  rw [← (transl_basic g (gone N)).1 (conePt N v) F]
  refine hvanish _ ?_
  rw [← hgmap]
  exact Ideal.mem_map_of_mem (transl g) hF

/-- `MeetsG 𝔓` supplies a point of `ZG 𝔓`: normalising the cone point by the torus scaling. -/
theorem exists_mem_ZG_of_meetsG {𝔓 : Ideal (MR N)} (hH : MultiHom N 𝔓)
    (hG : MeetsG N 𝔓) : ∃ v, v ∈ ZG 𝔓 := by
  obtain ⟨x, hxG, hxle⟩ := hG
  have hlam : ∀ i : Fin (N + 1), x (i, (0 : Fin 2)) ≠ 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa using hxG.1
    · intro k
      exact (hxG.2 k).1
  set v : Fin (N + 1) → ℂ := fun i => x (i, (1 : Fin 2)) / x (i, (0 : Fin 2)) with hvdef
  have hvG : InG v := by
    intro i
    rw [hvdef]
    exact div_ne_zero (hxG.2 i).2 (hxG.2 i).1
  refine ⟨v, hvG, ?_⟩
  intro F hF
  have hfin := MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) F
  have hsum := MvPolynomial.sum_weightedHomogeneousComponent (mdeg N) F
  rw [finsum_eq_sum _ hfin] at hsum
  rw [← hsum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hFd : (MvPolynomial.weightedHomogeneousComponent (mdeg N) d F) ∈ 𝔓 := hH F hF d
  have hx0 : MvPolynomial.eval x (MvPolynomial.weightedHomogeneousComponent (mdeg N) d F) = 0 := by
    simpa [ptIdeal] using hxle hFd
  have hhom : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      (MvPolynomial.weightedHomogeneousComponent (mdeg N) d F) d :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d F
  have hpt : (fun w : Fin (N + 1) × Fin 2 => x (w.1, (0 : Fin 2)) * conePt N v w) = x := by
    funext w
    obtain ⟨i, j⟩ := w
    refine Fin.cases ?_ ?_ j
    · simp [conePt]
    · intro e
      simp only [conePt, hvdef]
      rw [if_neg (by simp), ← mul_div_assoc, mul_div_cancel_left₀ _ (hlam i)]
      refine congrArg x ?_
      ext <;> simp
  have hscale := eval_scale_of_isWeightedHomogeneous hhom (fun i => x (i, (0 : Fin 2))) (conePt N v)
  rw [hpt] at hscale
  have hne : (∏ i : Fin (N + 1), x (i, (0 : Fin 2)) ^ (d i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hlam i)
  have hzero := hx0
  rw [hscale] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · exact absurd h hne
  · exact h

end ZGSubIdeal


section InSubGroup

variable {N : ℕ}

/-- The points of `G'` lie on the cone over `G`. -/
theorem InSub_imp_InG {ρ : ℕ} {ε : Bool} {M : Fin ρ → Fin N → ℤ} {y : Fin (N + 1) → ℂ}
    (h : InSub N ρ ε M y) : InG y := h.2.1

theorem inv_zpow_mul_zpow (a : ℂ) (ha : a ≠ 0) (n : ℤ) : (a⁻¹ : ℂ) ^ n * a ^ n = 1 := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [zpow_natCast, zpow_natCast, ← mul_pow, inv_mul_cancel₀ ha, one_pow]
  · obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
    rw [zpow_negSucc, zpow_negSucc, inv_pow, inv_inv, mul_inv_cancel₀ (pow_ne_zero _ ha)]

theorem InSub_gmul {ρ : ℕ} {ε : Bool} {M : Fin ρ → Fin N → ℤ}
    {a b : Fin (N + 1) → ℂ} (ha : InSub N ρ ε M a) (hb : InSub N ρ ε M b) :
    InSub N ρ ε M (gmul a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hε
    rw [gmul, Fin.cons_zero, ha.1 hε, hb.1 hε, add_zero]
  · intro i
    rw [gmul, Fin.cons_succ]
    exact mul_ne_zero (ha.2.1 i) (hb.2.1 i)
  · intro j
    rw [show (∏ i : Fin N, (gmul a b i.succ) ^ (M j i))
        = ∏ i : Fin N, (a i.succ) ^ (M j i) * (b i.succ) ^ (M j i) from
      Finset.prod_congr rfl fun i _ => by rw [gmul, Fin.cons_succ, mul_zpow]]
    rw [Finset.prod_mul_distrib, ha.2.2 j, hb.2.2 j, one_mul]

theorem InSub_ginv {ρ : ℕ} {ε : Bool} {M : Fin ρ → Fin N → ℤ} {a : Fin (N + 1) → ℂ}
    (ha : InSub N ρ ε M a) : InSub N ρ ε M (ginv a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hε
    rw [ginv, Fin.cons_zero, ha.1 hε, neg_zero]
  · intro i
    rw [ginv, Fin.cons_succ]
    exact inv_ne_zero (ha.2.1 i)
  · intro j
    have hne : ∀ i : Fin N, a i.succ ≠ 0 := fun i => ha.2.1 i
    rw [show (∏ i : Fin N, (ginv a i.succ) ^ (M j i))
        = ∏ i : Fin N, ((a i.succ)⁻¹) ^ (M j i) from
      Finset.prod_congr rfl fun i _ => by rw [ginv, Fin.cons_succ]]
    have h1 : (∏ i : Fin N, ((a i.succ)⁻¹) ^ (M j i)) *
        (∏ i : Fin N, (a i.succ) ^ (M j i)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => inv_zpow_mul_zpow _ (hne i) _
    rwa [ha.2.2 j, mul_one] at h1

theorem InSub_gone {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    InSub N ρ ε M (gone N) := gone_mem_InSub ρ ε M

end InSubGroup


section ZpowHelpers

theorem zpow_mul_of_ne_zero {x : ℂ} (hx : x ≠ 0) (m n : ℤ) : x ^ (m * n) = (x ^ m) ^ n := by
  have key := congrArg (fun z : ℂˣ => (z : ℂ)) (zpow_mul (Units.mk0 x hx) m n)
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using key

theorem mul_zpow_of_ne_zero {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (n : ℤ) :
    (x * y) ^ n = x ^ n * y ^ n := by
  have key := congrArg (fun z : ℂˣ => (z : ℂ)) (mul_zpow (Units.mk0 x hx) (Units.mk0 y hy) n)
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_mul] using key

theorem inv_zpow_of_ne_zero {x : ℂ} (hx : x ≠ 0) (n : ℤ) : (x⁻¹) ^ n = (x ^ n)⁻¹ := by
  have h1 : (x⁻¹) ^ n = x ^ (-n) := by
    rw [← zpow_neg_one (x := x), ← zpow_mul_of_ne_zero hx (-1 : ℤ) n, neg_one_mul]
  have h2 : (x ^ n)⁻¹ = x ^ (-n) := by
    rw [← zpow_neg_one (x := x ^ n), ← zpow_mul_of_ne_zero hx n (-1 : ℤ), mul_neg_one]
  rw [h1, h2]

end ZpowHelpers

section StepClasses

variable {N : ℕ}

/-- The class of the step point `sγ` modulo `G'`, in the coordinates of `cardMod`. -/
noncomputable def stepClass {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (θ : Fin N → ℂ)
    (s : ℕ) : ℂ × (Fin ρ → ℂ) :=
  ((if ε then 0 else (s : ℂ)), fun j => ∏ i : Fin N, θ i ^ ((s : ℤ) * M j i))

theorem ptTheta_succ_ne_zero {N : ℕ} (θ : Fin N → ℂ) (hθ : ∀ i, θ i ≠ 0) (s : ℕ) (i : Fin N) :
    ptTheta θ s i.succ ≠ 0 := by
  rw [ptTheta, Fin.cons_succ]
  exact pow_ne_zero _ (hθ i)

theorem stepClass_chi {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (θ : Fin N → ℂ)
    (hθ : ∀ i, θ i ≠ 0) (s : ℕ) (j : Fin ρ) :
    (stepClass ε M θ s).2 j = ∏ i : Fin N, (ptTheta θ s i.succ) ^ (M j i) := by
  simp only [stepClass]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ptTheta, Fin.cons_succ]
  exact (zpow_mul_of_ne_zero (hθ i) (s : ℤ) (M j i)).trans (by rw [zpow_natCast])

theorem ptTheta_succ_inv {N : ℕ} (θ : Fin N → ℂ) (hθ : ∀ i, θ i ≠ 0) (s : ℕ) (i : Fin N) :
    (ginv (ptTheta θ s)) i.succ = ((ptTheta θ s) i.succ)⁻¹ := by
  rw [ginv, Fin.cons_succ]

theorem stepClass_eq_iff {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (θ : Fin N → ℂ)
    (hθ : ∀ i, θ i ≠ 0) (s s' : ℕ) :
    stepClass ε M θ s = stepClass ε M θ s' ↔
      InSub N ρ ε M (gmul (ptTheta θ s) (ginv (ptTheta θ s'))) := by
  have hchi : ∀ j : Fin ρ,
      (∏ i : Fin N, ((ptTheta θ s) i.succ * ((ptTheta θ s') i.succ)⁻¹) ^ (M j i)) =
        (∏ i : Fin N, ((ptTheta θ s) i.succ) ^ (M j i)) *
          (∏ i : Fin N, ((ptTheta θ s') i.succ) ^ (M j i))⁻¹ := by
    intro j
    have hpt : ∀ i : Fin N,
        ((ptTheta θ s) i.succ * ((ptTheta θ s') i.succ)⁻¹) ^ (M j i)
          = ((ptTheta θ s) i.succ) ^ (M j i) *
              (((ptTheta θ s') i.succ) ^ (M j i))⁻¹ := by
      intro i
      rw [mul_zpow_of_ne_zero (ptTheta_succ_ne_zero θ hθ s i)
            (inv_ne_zero (ptTheta_succ_ne_zero θ hθ s' i)) (M j i),
          inv_zpow_of_ne_zero (ptTheta_succ_ne_zero θ hθ s' i) (M j i)]
    rw [Finset.prod_congr rfl (fun i _ => hpt i), Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
  have hgm : ∀ i : Fin N,
      (gmul (ptTheta θ s) (ginv (ptTheta θ s'))) i.succ =
        (ptTheta θ s) i.succ * ((ptTheta θ s') i.succ)⁻¹ := by
    intro i
    rw [gmul, Fin.cons_succ, ptTheta_succ_inv θ hθ s' i]
  have hzero : (gmul (ptTheta θ s) (ginv (ptTheta θ s'))) 0 = (s : ℂ) - (s' : ℂ) := by
    simp [gmul, ginv, ptTheta, sub_eq_add_neg]
  constructor
  · intro h
    have h1 : (if ε then (0 : ℂ) else (s : ℂ)) = (if ε then (0 : ℂ) else (s' : ℂ)) :=
      congrArg Prod.fst h
    have h2 : ∀ j : Fin ρ, (∏ i : Fin N, (ptTheta θ s) i.succ ^ (M j i)) =
        ∏ i : Fin N, (ptTheta θ s') i.succ ^ (M j i) := by
      intro j
      have hj := congrFun (congrArg Prod.snd h) j
      rw [stepClass_chi ε M θ hθ s j, stepClass_chi ε M θ hθ s' j] at hj
      exact hj
    refine ⟨?_, ?_, ?_⟩
    · intro hε
      have hs : (s : ℂ) = (s' : ℂ) := by simpa [hε] using h1
      rw [hzero, hs, sub_self]
    · intro i
      rw [hgm i]
      exact mul_ne_zero (ptTheta_succ_ne_zero θ hθ s i)
        (inv_ne_zero (ptTheta_succ_ne_zero θ hθ s' i))
    · intro j
      have hpt : ∀ i : Fin N,
          ((gmul (ptTheta θ s) (ginv (ptTheta θ s'))) i.succ) ^ (M j i)
            = ((ptTheta θ s) i.succ * ((ptTheta θ s') i.succ)⁻¹) ^ (M j i) :=
        fun i => by rw [hgm i]
      rw [Finset.prod_congr rfl (fun i _ => hpt i), hchi j]
      have hne : (∏ i : Fin N, (ptTheta θ s') i.succ ^ (M j i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ =>
          zpow_ne_zero (M j i) (ptTheta_succ_ne_zero θ hθ s' i)
      rw [h2 j, mul_inv_cancel₀ hne]
  · intro h
    have h1 : (if ε then (0 : ℂ) else (s : ℂ)) = (if ε then (0 : ℂ) else (s' : ℂ)) := by
      by_cases hε : ε = true
      · simp [hε]
      · have hε' : ε = false := by cases ε <;> simp_all
        have h0 := h.1 hε'
        have hs : (s : ℂ) = (s' : ℂ) := by
          rw [hzero, sub_eq_zero] at h0
          exact h0
        simp [hε', hs]
    have h2 : ∀ j : Fin ρ, (∏ i : Fin N, (ptTheta θ s) i.succ ^ (M j i)) =
        ∏ i : Fin N, (ptTheta θ s') i.succ ^ (M j i) := by
      intro j
      rw [← stepClass_chi ε M θ hθ s j, ← stepClass_chi ε M θ hθ s' j]
      have hj := h.2.2 j
      have hpt : ∀ i : Fin N,
          ((gmul (ptTheta θ s) (ginv (ptTheta θ s'))) i.succ) ^ (M j i)
            = ((ptTheta θ s) i.succ * ((ptTheta θ s') i.succ)⁻¹) ^ (M j i) :=
        fun i => by rw [hgm i]
      rw [Finset.prod_congr rfl (fun i _ => hpt i)] at hj
      rw [hchi j] at hj
      rw [← stepClass_chi ε M θ hθ s j, ← stepClass_chi ε M θ hθ s' j] at hj
      have hne : (stepClass ε M θ s').2 j ≠ 0 := by
        rw [stepClass_chi ε M θ hθ s' j]
        exact Finset.prod_ne_zero_iff.mpr fun i _ =>
          zpow_ne_zero (M j i) (ptTheta_succ_ne_zero θ hθ s' i)
      exact (mul_inv_eq_one₀ hne).mp hj
    refine Prod.ext ?_ ?_
    · simpa only [stepClass] using h1
    · funext j
      rw [stepClass_chi ε M θ hθ s j, stepClass_chi ε M θ hθ s' j]
      exact h2 j

end StepClasses

section CosetDictionary

variable {N : ℕ}

theorem transl_gone_eq_id : transl (gone N) = AlgHom.id ℂ (MR N) :=
  AlgHom.ext fun _ => transl_gone_apply _

theorem map_transl_gone (I : Ideal (MR N)) : Ideal.map (transl (gone N)) I = I := by
  rw [transl_gone_eq_id]
  simpa using Ideal.map_id (R := MR N) I

/-- `map (transl a) ∘ map (transl b) = map (transl (a·b))` on ideals. -/
theorem map_transl_transl (a b : Fin (N + 1) → ℂ) (I : Ideal (MR N)) :
    (I.map (transl b)).map (transl a) = I.map (transl (gmul a b)) := by
  have hcomp : (transl a).comp (transl b) = transl (gmul a b) :=
    AlgHom.ext fun F => (transl_basic a b).2.2.1 F
  rw [Ideal.map_mapₐ (transl b) (transl a), hcomp]

/-- A multihomogeneous polynomial lies in `subIdeal` iff it vanishes on `G'`. -/
theorem mem_subIdeal_iff {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M)
    {F : MR N} (hF : ∃ d, F ∈ homPiece N d) :
    F ∈ subIdeal N ρ ε M ↔ ∀ y, InSub N ρ ε M y →
      MvPolynomial.eval (conePt N y) F = 0 := by
  refine ⟨fun hFmem y hy => ?_, fun hvan => ?_⟩
  · have hle : subIdeal N ρ ε M ≤ ptIdeal N (conePt N y) := by
      rw [subIdeal, Ideal.span_le]
      rintro G ⟨⟨d, hd⟩, hGvan⟩
      have := hGvan y hy
      simpa [ptIdeal] using this
    have := hle hFmem
    simpa [ptIdeal] using this
  · refine mem_of_vanish_ZG (subIdeal N ρ ε M) (subIdeal_isPrime ε M hM)
      (multiHom_subIdeal N ρ ε M) (meetsG_subIdeal ρ ε M) F hF ?_
    intro v hv
    rw [ZG_subIdeal_eq_InSub] at hv
    exact hvan v hv

theorem map_transl_subIdeal_le {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M)
    {g : Fin (N + 1) → ℂ} (hg : InSub N ρ ε M g) :
    Ideal.map (transl g) (subIdeal N ρ ε M) ≤ subIdeal N ρ ε M := by
  rw [Ideal.map_le_iff_le_comap]
  intro F hF
  rw [Ideal.mem_comap]
  have hfin := MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) F
  have hsum := MvPolynomial.sum_weightedHomogeneousComponent (mdeg N) F
  rw [finsum_eq_sum _ hfin] at hsum
  rw [← hsum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hFd : MvPolynomial.weightedHomogeneousComponent (mdeg N) d F ∈ subIdeal N ρ ε M :=
    (multiHom_subIdeal N ρ ε M) F hF d
  have hhom : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      (MvPolynomial.weightedHomogeneousComponent (mdeg N) d F) d :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d F
  refine (mem_subIdeal_iff ε M hM ⟨d, by
    rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact (transl_basic g (gone N)).2.2.2.1 d _ (by
      rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]; exact hhom)⟩).mpr ?_
  intro y hy
  rw [(transl_basic g (gone N)).1 (conePt N y) _]
  rw [(transl_basic g (gone N)).2.1 y]
  exact (mem_subIdeal_iff ε M hM ⟨d, by
    rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]; exact hhom⟩).mp hFd
    (gmul g y) (InSub_gmul hg hy)

theorem map_transl_subIdeal_of_mem {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M)
    {g : Fin (N + 1) → ℂ} (hg : InSub N ρ ε M g) :
    Ideal.map (transl g) (subIdeal N ρ ε M) = subIdeal N ρ ε M := by
  refine le_antisymm (map_transl_subIdeal_le ε M hM hg) ?_
  have h := map_transl_subIdeal_le ε M hM (InSub_ginv hg)
  have hgg : gmul g (ginv g) = gone N := by
    rw [gmul_comm]; exact gmul_ginv_self (InSub_imp_InG hg)
  calc subIdeal N ρ ε M
      = Ideal.map (transl (gone N)) (subIdeal N ρ ε M) := (map_transl_gone _).symm
    _ = Ideal.map (transl (gmul g (ginv g))) (subIdeal N ρ ε M) := by rw [hgg]
    _ = Ideal.map (transl g) (Ideal.map (transl (ginv g)) (subIdeal N ρ ε M)) :=
        (map_transl_transl g (ginv g) _).symm
    _ ≤ Ideal.map (transl g) (subIdeal N ρ ε M) := Ideal.map_mono h

theorem isPrime_cosetIdeal {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M)
    (v : Fin (N + 1) → ℂ) (hv : InG v) : (cosetIdeal v ε M).IsPrime := by
  have hEq : cosetIdeal v ε M = Ideal.comap (transl v) (subIdeal N ρ ε M) := by
    ext F
    rw [Ideal.mem_comap]
    rw [cosetIdeal]
    constructor
    · intro hF
      have h1 : transl v F ∈ Ideal.map (transl v) (Ideal.map (transl (ginv v)) (subIdeal N ρ ε M)) :=
        Ideal.mem_map_of_mem (transl v) hF
      rwa [map_transl_transl, show gmul v (ginv v) = gone N from by
            rw [gmul_comm]; exact gmul_ginv_self hv, map_transl_gone] at h1
    · intro hF
      have h1 : transl (ginv v) (transl v F) ∈
          Ideal.map (transl (ginv v)) (subIdeal N ρ ε M) :=
        Ideal.mem_map_of_mem (transl (ginv v)) hF
      rwa [(transl_basic v (ginv v)).2.2.2.2 hv F] at h1
  rw [hEq]
  haveI := subIdeal_isPrime ε M hM
  exact inferInstance

theorem multiHom_cosetIdeal {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ)
    (g : Fin (N + 1) → ℂ) : MultiHom N (cosetIdeal g ε M) := by
  letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) :=
    MvPolynomial.weightedGradedAlgebra ℂ (mdeg N)
  have hgen : ∀ x ∈ ({F : MR N | (∃ d, F ∈ homPiece N d) ∧
      ∀ y, InSub N ρ ε M y → MvPolynomial.eval (conePt N y) F = 0} : Set (MR N)),
      SetLike.IsHomogeneousElem (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N))
        (transl (ginv g) x) := by
    rintro x ⟨⟨d, hd⟩, -⟩
    exact ⟨d, (transl_basic (ginv g) (gone N)).2.2.2.1 d x hd⟩
  have hspan : cosetIdeal g ε M = Ideal.span ((transl (ginv g)) ''
      {F : MR N | (∃ d, F ∈ homPiece N d) ∧
        ∀ y, InSub N ρ ε M y → MvPolynomial.eval (conePt N y) F = 0}) := by
    rw [cosetIdeal, subIdeal, Ideal.map_span]
  have hI : (cosetIdeal g ε M).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N)) := by
    rw [hspan]
    exact Ideal.homogeneous_span _ _ (by rintro x ⟨y, hy, rfl⟩; exact hgen y hy)
  intro p hp d
  exact (MvPolynomial.mem_iff_weightedHomogeneousComponent_mem ℂ (mdeg N) hI p).mp hp d

/-- The `G`-points of `Z(cosetIdeal σ)` are the coset `σ·G'`. -/
theorem ZG_cosetIdeal {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M)
    (σ : Fin (N + 1) → ℂ) (hσ : InG σ) :
    {y | InG y ∧ ∀ F ∈ cosetIdeal σ ε M, MvPolynomial.eval (conePt N y) F = 0}
      = {y | InG y ∧ InSub N ρ ε M (gmul (ginv σ) y)} := by
  ext y
  constructor
  · rintro ⟨hyG, hyv⟩
    refine ⟨hyG, ?_⟩
    rw [← ZG_subIdeal_eq_InSub]
    refine ⟨gmul_mem_InG (ginv_InG hσ) hyG, ?_⟩
    intro F' hF'
    have h := hyv _ (Ideal.mem_map_of_mem (transl (ginv σ)) hF')
    rw [(transl_basic (ginv σ) (gone N)).1, (transl_basic (ginv σ) (gone N)).2.1] at h
    exact h
  · rintro ⟨hyG, hy⟩
    refine ⟨hyG, ?_⟩
    intro F hF
    have hle : cosetIdeal σ ε M ≤ ptIdeal N (conePt N y) := by
      rw [cosetIdeal, Ideal.map_le_iff_le_comap]
      intro F' hF'
      rw [Ideal.mem_comap, ptIdeal, RingHom.mem_ker]
      have hfin := MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) F'
      have hsum := MvPolynomial.sum_weightedHomogeneousComponent (mdeg N) F'
      rw [finsum_eq_sum _ hfin] at hsum
      conv_lhs => rw [← hsum]
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hFd : MvPolynomial.weightedHomogeneousComponent (mdeg N) d F' ∈ subIdeal N ρ ε M :=
        (multiHom_subIdeal N ρ ε M) F' hF' d
      have hhom : MvPolynomial.IsWeightedHomogeneous (mdeg N)
          (MvPolynomial.weightedHomogeneousComponent (mdeg N) d F') d :=
        MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d F'
      have hvan := (mem_subIdeal_iff ε M hM ⟨d, by
        rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]; exact hhom⟩).mp hFd
      have hpt := hvan (gmul (ginv σ) y) hy
      rw [(transl_basic (ginv σ) (gone N)).1 (conePt N y) _,
        (transl_basic (ginv σ) (gone N)).2.1 y]
      exact hpt
    have := hle hF
    simpa [ptIdeal] using this

end CosetDictionary

section CosetPrimeGap

variable {N : ℕ}

theorem cosetIdeal_eq_iff {ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M)
    (σ σ' : Fin (N + 1) → ℂ) (hσ : InG σ) (hσ' : InG σ') :
    cosetIdeal σ ε M = cosetIdeal σ' ε M ↔ InSub N ρ ε M (gmul σ (ginv σ')) := by
  constructor
  · intro h
    have hmemσ : σ ∈ {y | InG y ∧ ∀ F ∈ cosetIdeal σ ε M, MvPolynomial.eval (conePt N y) F = 0} := by
      rw [ZG_cosetIdeal ε M hM σ hσ]
      exact ⟨hσ, by rw [gmul_ginv_self hσ]; exact InSub_gone ε M⟩
    have hmem' : InSub N ρ ε M (gmul (ginv σ') σ) := by
      have h2 := hmemσ
      rw [h] at h2
      rw [ZG_cosetIdeal ε M hM σ' hσ'] at h2
      exact h2.2
    rwa [gmul_comm] at hmem'
  · intro h
    have hgrp : gmul (ginv σ) (gmul σ (ginv σ')) = ginv σ' := by
      rw [← gmul_assoc, gmul_ginv_self hσ, gmul_gone_left]
    rw [cosetIdeal, cosetIdeal]
    calc (subIdeal N ρ ε M).map (transl (ginv σ))
        = ((subIdeal N ρ ε M).map (transl (gmul σ (ginv σ')))).map (transl (ginv σ)) := by
          rw [map_transl_subIdeal_of_mem ε M hM h]
      _ = (subIdeal N ρ ε M).map (transl (gmul (ginv σ) (gmul σ (ginv σ')))) :=
          map_transl_transl (ginv σ) (gmul σ (ginv σ')) (subIdeal N ρ ε M)
      _ = (subIdeal N ρ ε M).map (transl (ginv σ')) := by rw [hgrp]

end CosetPrimeGap

section DimGap

variable {N : ℕ}

/-- `dim G' ≤ dim Z(𝔓)`. -/
theorem rayDim_subIdeal_le (D : Fin (N + 1) → ℕ) (hD : ∀ i, 1 ≤ D i)
    (𝔓 : Ideal (MR N)) (h𝔓 : 𝔓.IsPrime) (hH : MultiHom N 𝔓) (hG : MeetsG N 𝔓)
    (ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M)
    (hsub : subSet N ρ ε M ⊆ stabG 𝔓) :
    rayDim N (fsD D) (subIdeal N ρ ε M) ≤ rayDim N (fsD D) 𝔓 := by
  obtain ⟨v, hv⟩ := exists_mem_ZG_of_meetsG hH hG
  have hvG : InG v := hv.1
  -- `𝔓 ≤ cosetIdeal v ε M`
  have hle : 𝔓 ≤ cosetIdeal v ε M := by
    intro F hF
    rw [cosetIdeal]
    have hfin := MvPolynomial.weightedHomogeneousComponent_finsupp (w := mdeg N) F
    have hsum := MvPolynomial.sum_weightedHomogeneousComponent (mdeg N) F
    rw [finsum_eq_sum _ hfin] at hsum
    rw [← hsum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hFd : MvPolynomial.weightedHomogeneousComponent (mdeg N) d F ∈ 𝔓 := hH F hF d
    have hhom : MvPolynomial.IsWeightedHomogeneous (mdeg N)
        (MvPolynomial.weightedHomogeneousComponent (mdeg N) d F) d :=
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d F
    have hsubd : transl v (MvPolynomial.weightedHomogeneousComponent (mdeg N) d F) ∈
        subIdeal N ρ ε M := by
      refine (mem_subIdeal_iff ε M hM ⟨d, by
        rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
        exact (transl_basic v (gone N)).2.2.2.1 d _ (by
          rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]; exact hhom)⟩).mpr ?_
      intro z hz
      rw [(transl_basic v (gone N)).1 (conePt N z) _]
      rw [(transl_basic v (gone N)).2.1 z]
      exact (mem_ZG_of_stab hv (hsub hz)).2 _ hFd
    rw [← (transl_basic v (ginv v)).2.2.2.2 hvG
      (MvPolynomial.weightedHomogeneousComponent (mdeg N) d F)]
    exact Ideal.mem_map_of_mem (transl (ginv v)) hsubd
  have hq : (cosetIdeal v ε M).IsPrime := isPrime_cosetIdeal ε M hM v hvG
  have hqH : MultiHom N (cosetIdeal v ε M) := multiHom_cosetIdeal ε M v
  have hq0 : rayPoly N (fsD D) (cosetIdeal v ε M) ≠ 0 :=
    rayPoly_ne_zero_of_meetsG (fsD D) (by intro i; simpa [fsD] using hD i) _
      hqH (meetsG_cosetIdeal ρ ε M v hvG)
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hlt' := rayDim_lt_of_lt (fsD D) (by intro i; simpa [fsD] using hD i) 𝔓
      (cosetIdeal v ε M) h𝔓 hq hH hqH hlt hq0
    rw [rayDim_cosetIdeal (fsD D) v hvG ρ ε M] at hlt'
    exact le_of_lt hlt'
  · rw [heq, rayDim_cosetIdeal (fsD D) v hvG ρ ε M]

end DimGap



theorem stab_step {N q : ℕ} (P : MvPolynomial (Fin (N + 1)) ℂ) (hP : P ≠ 0)
    (D : Fin (N + 1) → ℕ) (hD : ∀ i, 1 ≤ D i) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ) (hθ : ∀ i, θ i ≠ 0) (A B S T : ℕ)
    (𝔓 : Ideal (MR N)) (h𝔓 : 𝔓.IsPrime) (hG : MeetsG N 𝔓)
    (h1 : 𝔓 ∈ (chainIdeal w θ D P A B).minimalPrimes)
    (h2 : chainIdeal w θ D P (A + S) (B + T) ≤ 𝔓)
    (hmax : ∀ p ∈ (chainIdeal w θ D P A B).minimalPrimes, MeetsG N p →
      rayDim N (fsD D) p ≤ rayDim N (fsD D) 𝔓) :
    ∃ (ε : Bool) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ), ρ ≤ N ∧ PrimSys M ∧
      rayDim N (fsD D) (subIdeal N ρ ε M) ≤ rayDim N (fsD D) 𝔓 ∧
      (((T + ellW w ε M).choose (ellW w ε M) : ℕ) : ℚ) * (cardMod ε M θ S : ℚ) *
          rayDeg N (fsD D) (subIdeal N ρ ε M) ≤
        ((N + 1).factorial : ℚ) * ∏ i, (D i : ℚ) := by
  classical
  -- ### 0. multihomogeneity of the chain ideal and of `𝔓`
  have hHsol : MultiHom N (chainIdeal w θ D P A B) := multiHom_chainIdeal w θ D P A B hdeg
  have hH𝔓 : MultiHom N 𝔓 := multiHom_minimalPrimes hHsol h1
  set I : Ideal (MR N) := chainIdeal w θ D P A B with hIdef
  -- ### 1. the connected subgroup `G' = subSet N ρ ε M` of `stabG 𝔓`
  obtain ⟨ε, ρ, M, hρN, hM, hsub, F₂, -, hF₂cov⟩ :=
    closedSub_structure (stabG 𝔓) (stab_closedSub 𝔓 hH𝔓)
  refine ⟨ε, ρ, M, hρN, hM, ?_, ?_⟩
  · -- `dim G' ≤ dim Z(𝔓)`
    exact rayDim_subIdeal_le D hD 𝔓 h𝔓 hH𝔓 hG ρ ε M hM hsub
  · -- ### 2. the multiplicity bound
    set J : Ideal (MR N) := Ideal.span (bigGen w θ D P A B 𝔓) with hJdef
    -- the covering of `Hset 0` by `G'`-cosets
    obtain ⟨F₁, hF₁⟩ :=
      hset_zero_cosets (fsD D) hD w I 𝔓 hHsol h𝔓 h1 hG hmax
    have hcov : Hset w 𝔓 I 0 ⊆
        ⋃ f ∈ F₁.product F₂, gmul (gmul f.1 f.2) '' subSet N ρ ε M :=
      cover_combine _ _ _ _ _ hF₁ hF₂cov
    -- the same cover, indexed by single elements of `G` instead of pairs
    set Fcov : Finset (Fin (N + 1) → ℂ) := (F₁.product F₂).image (fun p => gmul p.1 p.2)
      with hFcovdef
    have hcov' : Hset w 𝔓 I 0 ⊆ ⋃ f ∈ Fcov, gmul f '' subSet N ρ ε M := by
      intro x hx
      rcases Set.mem_iUnion.mp (hcov hx) with ⟨p, hp⟩
      rcases Set.mem_iUnion.mp hp with ⟨hpF, hxp⟩
      refine Set.mem_iUnion.mpr ⟨gmul p.1 p.2, Set.mem_iUnion.mpr ⟨?_, hxp⟩⟩
      rw [hFcovdef]
      exact Finset.mem_image.mpr ⟨p, hpF, rfl⟩
    -- the classes of the step points modulo `G'`
    set classes : Finset (ℂ × (Fin ρ → ℂ)) :=
      (Finset.range (S + 1)).image (stepClass ε M θ) with hclasses
    -- representatives
    set rep : ℂ × (Fin ρ → ℂ) → ℕ := fun c =>
      if h : ∃ s ∈ Finset.range (S + 1), stepClass ε M θ s = c then Classical.choose h else 0
      with hrepdef
    have hrep (c : ℂ × (Fin ρ → ℂ)) (hc : c ∈ classes) :
        rep c ∈ Finset.range (S + 1) ∧ stepClass ε M θ (rep c) = c := by
      have hex : ∃ s ∈ Finset.range (S + 1), stepClass ε M θ s = c := by
        rw [hclasses, Finset.mem_image] at hc
        obtain ⟨s, hs, hsc⟩ := hc
        exact ⟨s, hs, hsc⟩
      have : rep c = Classical.choose hex := by
        simp only [hrepdef]
        rw [dif_pos hex]
      rw [this]
      exact Classical.choose_spec hex
    set prime : ℂ × (Fin ρ → ℂ) → Ideal (MR N) :=
      fun c => cosetIdeal (ptTheta θ (rep c)) ε M with hprimedef
    have hprime_mem (c : ℂ × (Fin ρ → ℂ)) (hc : c ∈ classes) : prime c ∈ J.minimalPrimes := by
      have hmem := (hrep c hc).1
      have hs : rep c ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
      exact coset_minimalPrime w θ D P hdeg A B 𝔓 h𝔓 hH𝔓 hG ε M hM hsub
        Fcov (by simpa [hIdef] using hcov') (ptTheta θ (rep c))
        (by simpa [hIdef] using ptTheta_mem_hset_zero w θ hθ D P A B S T 𝔓 h2 (rep c) hs)
    have hprime_len (c : ℂ × (Fin ρ → ℂ)) (hc : c ∈ classes) :
        (((T + ellW w ε M).choose (ellW w ε M) : ℕ) : ℕ∞) ≤ primLen J (prime c) := by
      have hmem := (hrep c hc).1
      have hs : rep c ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
      exact coset_length w θ D P hdeg A B T 𝔓 h𝔓 hH𝔓 hG ε M hM hsub (ptTheta θ (rep c))
        (hset_contains_steps w θ hθ D P A B S T 𝔓 h2 (rep c) hs)
        (by simpa [hJdef, hprimedef] using hprime_mem c hc)
    have hprime_InG (c : ℂ × (Fin ρ → ℂ)) : InG (ptTheta θ (rep c)) :=
      ptTheta_mem_InG θ hθ _
    have hprime_inj (c c' : ℂ × (Fin ρ → ℂ)) (hc : c ∈ classes) (hc' : c' ∈ classes)
        (heq : prime c = prime c') : c = c' := by
      have hclass := (cosetIdeal_eq_iff ε M hM _ _ (hprime_InG c) (hprime_InG c')).mp heq
      have hclass' : stepClass ε M θ (rep c) = stepClass ε M θ (rep c') :=
        (stepClass_eq_iff ε M θ hθ (rep c) (rep c')).mpr hclass
      rw [← (hrep c hc).2, ← (hrep c' hc').2]
      exact hclass'
    -- nonnegativity of `rayDeg (subIdeal ...)`
    have hdeg_nonneg : (0 : ℚ) ≤ rayDeg N (fsD D) (subIdeal N ρ ε M) :=
      rayDeg_nonneg_aux (fsD D) (subIdeal N ρ ε M)
    -- the sum over the classes is bounded by the partial sum over the primes
    have hsum_le : (∑ c ∈ classes,
          (((T + ellW w ε M).choose (ellW w ε M) : ℕ) : ℚ) * rayDeg N (fsD D) (subIdeal N ρ ε M))
        ≤ ∑ c ∈ classes, ((primLen J (prime c)).toNat : ℚ) * rayDeg N (fsD D) (prime c) := by
      refine Finset.sum_le_sum fun c hc => ?_
      rw [rayDeg_cosetIdeal (fsD D) (ptTheta θ (rep c)) (hprime_InG c) ρ ε M]
      have hC : (((T + ellW w ε M).choose (ellW w ε M) : ℕ) : ℚ) ≤
          ((primLen J (prime c)).toNat : ℚ) := by
        have h2' := hprime_len c hc
        rw [← ENat.natCast_toNat (primLen_ne_top J (prime c) (hprime_mem c hc))] at h2'
        exact_mod_cast h2'
      nlinarith [hdeg_nonneg]
    -- the sum over the primes is bounded by the Bezout bound
    have hsum_bound : (∑ c ∈ classes, ((primLen J (prime c)).toNat : ℚ) * rayDeg N (fsD D) (prime c))
        ≤ rayDeg N (fsD D) ⊥ := by
      have hinj : Set.InjOn prime (↑classes : Set (ℂ × (Fin ρ → ℂ))) :=
        fun a ha b hb h => hprime_inj a b ha hb h
      have himg : (∑ p ∈ classes.image prime, ((primLen J p).toNat : ℚ) * rayDeg N (fsD D) p)
          = ∑ c ∈ classes, ((primLen J (prime c)).toNat : ℚ) * rayDeg N (fsD D) (prime c) :=
        Finset.sum_image hinj
      rw [← himg]
      refine sum_minimalPrimes_le (fsD D) hD (bigGen w θ D P A B 𝔓) ?_ (classes.image prime) ?_
      · intro Q hQ
        obtain ⟨v, hv, Q₀, hQ₀, rfl⟩ := hQ
        obtain ⟨s, t, hs, ht, rfl⟩ := hQ₀
        exact (transl_basic v (gone N)).2.2.2.1 (fsD D) _
          ((transl_basic (ptTheta θ s) (gone N)).2.2.2.1 (fsD D) _
            ((derH_basic w).1 t (fsD D) (homog D P) (homog_basic D P hdeg).1))
      · intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨c, hc, rfl⟩ := hp
        exact ⟨hprime_mem c hc, meetsG_cosetIdeal ρ ε M (ptTheta θ (rep c)) (hprime_InG c)⟩
    -- the explicit value of the left-hand side
    have hcard : classes.card = cardMod ε M θ S := by
      rw [hclasses, cardMod]
      rfl
    have hLHS : (∑ c ∈ classes,
          (((T + ellW w ε M).choose (ellW w ε M) : ℕ) : ℚ) * rayDeg N (fsD D) (subIdeal N ρ ε M))
        = (((T + ellW w ε M).choose (ellW w ε M) : ℕ) : ℚ) * (cardMod ε M θ S : ℚ) *
            rayDeg N (fsD D) (subIdeal N ρ ε M) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    have hbot : rayDeg N (fsD D) ⊥ = ((N + 1).factorial : ℚ) * ∏ i, (D i : ℚ) := by
      rw [(rayDeg_bot (fsD D) (by intro i; simpa [fsD] using hD i)).2.2]
      congr 1
    rw [← hLHS]
    refine le_trans hsum_le (le_trans hsum_bound ?_)
    rw [hbot]

end Work.BW

/-! ## Status of this node (for the project lead)

The proof below is complete: it uses only sibling nodes of this workspace (no local stand-ins, no
`sorry`).  At the time of writing, `#print axioms Work.BW.stab_step` reports exactly
`[propext, sorryAx, Classical.choice, Quot.sound]`, where the single `sorryAx` is inherited from
two *other* nodes that are still unfinished:

* `Submission/Work/BW/RB/A4.lean:179` (`Srel_cut`, the hypersurface-cutting step of the refined
  Bézout theorem) -- reached through `sum_minimalPrimes_le` / `refined_bezout`;
* `Submission/Work/BW/wuestholz_length.lean` (Wüstholz's multiplicity estimate) -- reached through
  `coset_length`.

As soon as those two are sorry-free and their `.olean`s rebuilt, this node becomes axiom-clean and
`declare_proven` applies (nothing here needs changing). -/

end

/- SOURCE: Submission.Work.BW.exists_rat_kernel_functional -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If an integral vector `u` is not a rational combination of the rows of `M : Fin ρ → Fin N → ℤ`,
then there is a rational vector `ξ` killed by `M` whose pairing with `u` is nonzero.
(Suggested route: let `Mᵀ : ℚ^ρ →ₗ ℚ^N` be the row map, `L` the functional `ξ ↦ ⟨u, ξ⟩`; if `L`
vanished on `ker Mᵀ` then `L ∈ (ker Mᵀ).dualAnnihilator = Mᵀ.dualMap.range`
(`LinearMap.range_dualMap_eq_dualAnnihilator_ker`), so `L = φ ∘ Mᵀ` for some `φ`, and evaluating at
the basis vectors `Pi.single m 1` writes `u` as a rational combination of the rows, contradicting
`hu`; use `LinearMap.pi_apply_eq_sum_univ`.) -/
theorem exists_rat_kernel_functional {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (u : Fin N → ℤ)
    (hu : ¬ ∃ c : Fin ρ → ℚ, ∀ m, (u m : ℚ) = ∑ r, c r * (M r m : ℚ)) :
    ∃ ξ : Fin N → ℚ, (∀ j, ∑ m, (M j m : ℚ) * ξ m = 0) ∧ (∑ m, (u m : ℚ) * ξ m) ≠ 0 := by
  classical
  -- The transpose of `M` as a linear map `ℚ^N →ₗ ℚ^ρ`; its `r`-th component is row `r` of `M`.
  let MT : (Fin N → ℚ) →ₗ[ℚ] (Fin ρ → ℚ) := (Matrix.of (fun r m => (M r m : ℚ))).toLin'
  -- The functional `ξ ↦ ⟨u, ξ⟩`.
  let L : (Fin N → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun ξ => ∑ m, (u m : ℚ) * ξ m
      map_add' := by intro a b; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        apply Finset.sum_congr rfl; intro m _; ring }
  have hMT : ∀ (ξ : Fin N → ℚ) (j : Fin ρ), MT ξ j = ∑ m, (M j m : ℚ) * ξ m := by
    intro ξ j
    simp only [MT, Matrix.toLin'_apply, Matrix.mulVec, Matrix.of_apply, dotProduct]
  -- Suppose no such `ξ` exists.
  by_contra hcon
  -- Then `L` annihilates the kernel of `MT`.
  have hL : L ∈ MT.ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro ξ hξ
    have hξ0 : MT ξ = 0 := LinearMap.mem_ker.mp hξ
    have hξ' : ∀ j, ∑ m, (M j m : ℚ) * ξ m = 0 := by
      intro j
      have := congrFun hξ0 j
      rwa [hMT] at this
    show (∑ m, (u m : ℚ) * ξ m) = 0
    by_contra hne
    exact hcon ⟨ξ, hξ', hne⟩
  -- So `L` factors through `MT`: `L = φ ∘ MT`.
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hL
  obtain ⟨φ, hφ⟩ := hL
  have hφ' : ∀ ξ : Fin N → ℚ, φ (MT ξ) = L ξ := by
    intro ξ
    have h := congrFun (congrArg DFunLike.coe hφ) ξ
    rwa [LinearMap.dualMap_apply] at h
  -- Evaluating at the basis vectors writes `u` as a rational combination of the rows of `M`.
  refine absurd ?_ hu
  refine ⟨fun r => φ (fun k => if r = k then (1:ℚ) else 0), fun m => ?_⟩
  have h1 : (u m : ℚ) = L (fun k => if m = k then (1:ℚ) else 0) := by
    simp only [L]
    simp
  rw [h1, ← hφ']
  have h2 : MT (fun k => if m = k then (1:ℚ) else 0) = fun j => (M j m : ℚ) := by
    funext j
    rw [hMT]
    simp
  rw [h2]
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_comm]

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_cplx_kernel_notMem_int -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Scaling a rational kernel vector: if the rational vector `ξ` is killed by `M` and pairs
nontrivially with `u : Fin N → ℤ`, there is a complex vector `z` killed by `M` with `⟨u, z⟩ ∉ ℤ`.
(Suggested route: set `q : ℚ := ∑ m, (u m : ℚ) * ξ m` (`q ≠ 0`), `c : ℂ := Complex.I / (q : ℂ)` and
`z m := c * (ξ m : ℂ)`; then `∑ m, (M j m : ℂ) * z m = c * ((∑ m, (M j m : ℚ) * ξ m : ℚ) : ℂ) = 0`
and `∑ m, (u m : ℂ) * z m = Complex.I`, which is not an integer since its imaginary part is `1`.) -/
theorem exists_cplx_kernel_notMem_int {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (u : Fin N → ℤ)
    (ξ : Fin N → ℚ) (hA : ∀ j, ∑ m, (M j m : ℚ) * ξ m = 0)
    (hu : (∑ m, (u m : ℚ) * ξ m) ≠ 0) :
    ∃ z : Fin N → ℂ, (∀ j, ∑ m, (M j m : ℂ) * z m = 0) ∧
      ¬ ∃ n : ℤ, ∑ m, (u m : ℂ) * z m = (n : ℂ) := by
  let q : ℚ := ∑ m, (u m : ℚ) * ξ m
  let c : ℂ := Complex.I / (q : ℂ)
  let z : Fin N → ℂ := fun m => c * (ξ m : ℂ)
  have hqne : q ≠ 0 := hu
  have hcq : c * (q : ℂ) = Complex.I := by
    simp only [c]
    rw [div_mul_cancel₀]
    exact_mod_cast hqne
  have key : ∀ v : Fin N → ℚ,
      ∑ m, (v m : ℂ) * z m = c * ((∑ m, v m * ξ m : ℚ) : ℂ) := by
    intro v
    simp only [z]
    rw [show (∑ m, (v m : ℂ) * (c * (ξ m : ℂ)))
          = ∑ m, c * ((v m : ℂ) * (ξ m : ℂ)) from
        Finset.sum_congr rfl (fun m _ => by ring)]
    rw [← Finset.mul_sum]
    congr 1
    push_cast
    rfl
  refine ⟨z, ?_, ?_⟩
  · intro j
    have h1 : ∑ m, (M j m : ℂ) * z m = c * ((∑ m, (M j m : ℚ) * ξ m : ℚ) : ℂ) := by
      have hk := key (fun m => (M j m : ℚ))
      push_cast at hk ⊢
      exact hk
    rw [h1, hA j]
    simp
  · rintro ⟨n, hn⟩
    have h1 : ∑ m, (u m : ℂ) * z m = c * (q : ℂ) := by
      rw [show (q : ℂ) = ((∑ m, (u m : ℚ) * ξ m : ℚ) : ℂ) from rfl]
      have hk := key (fun m => (u m : ℚ))
      push_cast at hk ⊢
      exact hk
    have hI : ∑ m, (u m : ℂ) * z m = Complex.I := by
      rw [h1]; exact hcq
    rw [hI] at hn
    have := congrArg Complex.im hn
    simp at this

end Work.BW

end

/- SOURCE: Submission.Work.BW.char_linearIndependent -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000

namespace Work.BW

/-! # Linear independence of the characters `y ↦ ∏_m y_m ^ (v m)` on the torus `ker M`

Let `M : Fin ρ → Fin N → ℤ` be a primitive system of integer linear forms and let `𝒵` be the
`ℤ`-span of its rows. For a vector `v : Fin N → ℤ` the monomial character
`χ_v : y ↦ ∏_m y_m ^ (v m)` of the torus is trivial on the torus points of `ker M` exactly when
`v ∈ 𝒵`. We prove this here in the exponential parametrisation: a complex vector `z` with
`M z ∈ ℤ^ρ` gives a torus point `y_m = e^{2πi z_m}` of `ker M`, and then
`∏_m y_m ^ (v m) = e^{2πi ⟨v, z⟩}`.

The main use is the linear independence of pairwise distinct characters (`linearIndependent_monoidHom`,
Dedekind's theorem), which is the content of `char_linearIndependent` below. -/

/-- The additive group of "logarithms" of points of `ker M`: the complex vectors `z` whose
`M`-image is an integral vector. Exponentiating such a `z` coordinatewise,
`y_m = e^{2πi z_m}`, produces a torus point with `∏_m y_m ^ (M j m) = 1` for every row `j`. -/
def logKer {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) : AddSubgroup (Fin N → ℂ) where
  carrier := {z | ∀ j, ∃ n : ℤ, ∑ m, (M j m : ℂ) * z m = (n : ℂ)}
  zero_mem' := by intro j; exact ⟨0, by simp⟩
  add_mem' := by
    intro z w hz hw j
    obtain ⟨n, hn⟩ := hz j
    obtain ⟨n', hn'⟩ := hw j
    refine ⟨n + n', ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hn, hn', Int.cast_add]
  neg_mem' := by
    intro z hz j
    obtain ⟨n, hn⟩ := hz j
    refine ⟨-n, ?_⟩
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hn, Int.cast_neg]

/-- The character `y ↦ ∏_m y_m ^ (v m)` of the torus `ker M`, in the exponential parametrisation:
`z ↦ e^{2πi ⟨v, z⟩}`. -/
noncomputable def charM {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (v : Fin N → ℤ) :
    Multiplicative (logKer M) →* ℂ where
  toFun z := Complex.exp (2 * ↑Real.pi * Complex.I * ∑ m, (v m : ℂ) * (z.toAdd : Fin N → ℂ) m)
  map_one' := by simp
  map_mul' := by
    intro a b
    have hsum : ∑ m, (v m : ℂ) * ((a * b).toAdd : Fin N → ℂ) m
        = (∑ m, (v m : ℂ) * (a.toAdd : Fin N → ℂ) m)
          + ∑ m, (v m : ℂ) * (b.toAdd : Fin N → ℂ) m := by
      simp only [toAdd_mul, AddSubgroup.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hsum, mul_add, Complex.exp_add]

/-- `∏_m (e^{2πi z_m}) ^ (c_m) = e^{2πi ∑_m c_m z_m}`. -/
lemma prod_exp_zpow {N : ℕ} (c : Fin N → ℤ) (z : Fin N → ℂ) :
    ∏ m, (Complex.exp (2 * ↑Real.pi * Complex.I * z m)) ^ (c m)
      = Complex.exp (2 * ↑Real.pi * Complex.I * ∑ m, (c m : ℂ) * z m) := by
  have h1 : ∀ m, (Complex.exp (2 * ↑Real.pi * Complex.I * z m)) ^ (c m)
      = Complex.exp ((c m : ℂ) * (2 * ↑Real.pi * Complex.I * z m)) :=
    fun m => (Complex.exp_int_mul _ _).symm
  simp_rw [h1]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- An integral vector of the `ℚ`-span of the rows is not merely a rational combination; it is
already a rational combination in the sense needed to apply `exists_rat_kernel_functional`. -/
lemma not_rat_span_of_not_int_span {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M)
    (u : Fin N → ℤ) (hu : ¬ ∃ c : Fin ρ → ℤ, ∀ m, u m = ∑ r, c r * M r m) :
    ¬ ∃ c : Fin ρ → ℚ, ∀ m, (u m : ℚ) = ∑ r, c r * (M r m : ℚ) := by
  intro h
  apply ratSpan_saturation M hM u hu
  rw [Submodule.mem_span_range_iff_exists_fun ℚ]
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  funext m
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hc m).symm

/-- Linear independence of distinct characters on `ker M`: if `v : Fin k → Fin N → ℤ` has pairwise distinct classes modulo the `ℤ`-span `𝒵` of the rows of `M`, then a `ℂ`-linear combination of the characters `y ↦ ∏ₘ yₘ^{vᵢₘ}` vanishing on all torus points of `ker M` has all coefficients zero. (Distinct classes give distinct characters by a non-trivial character of the f.g. abelian group `ℤ^N/𝒵`; distinct characters are linearly independent by `linearIndependent_monoidHom`.) -/
theorem char_linearIndependent {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) {k : ℕ}
    (v : Fin k → Fin N → ℤ)
    (hv : ∀ i j, i ≠ j → ¬ ∃ c : Fin ρ → ℤ, ∀ m, v i m - v j m = ∑ r, c r * M r m)
    (cc : Fin k → ℂ)
    (h0 : ∀ y : Fin N → ℂ, (∀ i, y i ≠ 0) → (∀ j, ∏ i, y i ^ (M j i) = 1) →
        ∑ i, cc i * ∏ m, y m ^ (v i m) = 0) :
    ∀ i, cc i = 0 := by
  classical
  -- ### Step 1: distinct classes modulo `𝒵` give distinct characters
  have hdist : ∀ i j : Fin k, i ≠ j → charM M (v i) ≠ charM M (v j) := by
    intro i j hij heq
    -- the difference vector `u = v i - v j` is outside the row lattice
    have hnotZ : ¬ ∃ c : Fin ρ → ℤ, ∀ m, (fun m => v i m - v j m) m = ∑ r, c r * M r m :=
      hv i j hij
    have hnotQ : ¬ ∃ c : Fin ρ → ℚ, ∀ m, ((v i m - v j m : ℤ) : ℚ) = ∑ r, c r * (M r m : ℚ) :=
      not_rat_span_of_not_int_span M hM (fun m => v i m - v j m) hnotZ
    -- a rational kernel vector on which `⟨u, ·⟩` is nonzero, then scaled to a complex one
    obtain ⟨ξ, hξA, hξu⟩ := exists_rat_kernel_functional M (fun m => v i m - v j m) hnotQ
    obtain ⟨z, hzA, hzu⟩ :=
      exists_cplx_kernel_notMem_int M (fun m => v i m - v j m) ξ hξA hξu
    -- `z` is a logarithm of a point of `ker M`
    have hzmem : z ∈ logKer M := by
      intro j'
      refine ⟨0, ?_⟩
      rw [hzA j']
      norm_num
    -- ... at which the two characters differ
    have hpt : charM M (v i) (Multiplicative.ofAdd ⟨z, hzmem⟩)
        ≠ charM M (v j) (Multiplicative.ofAdd ⟨z, hzmem⟩) := by
      intro hw
      rw [show charM M (v i) (Multiplicative.ofAdd ⟨z, hzmem⟩)
            = Complex.exp (2 * ↑Real.pi * Complex.I * ∑ m, (v i m : ℂ) * z m) from rfl,
          show charM M (v j) (Multiplicative.ofAdd ⟨z, hzmem⟩)
            = Complex.exp (2 * ↑Real.pi * Complex.I * ∑ m, (v j m : ℂ) * z m) from rfl] at hw
      have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ∑ m, (v i m : ℂ) * z m
            - 2 * ↑Real.pi * Complex.I * ∑ m, (v j m : ℂ) * z m) = 1 := by
        rw [Complex.exp_sub, hw, div_self (Complex.exp_ne_zero _)]
      have hsub : 2 * ↑Real.pi * Complex.I * ∑ m, (v i m : ℂ) * z m
            - 2 * ↑Real.pi * Complex.I * ∑ m, (v j m : ℂ) * z m
          = 2 * ↑Real.pi * Complex.I * ∑ m, ((v i m - v j m : ℤ) : ℂ) * z m := by
        have h1 : (∑ m, (v i m : ℂ) * z m) - (∑ m, (v j m : ℂ) * z m)
            = ∑ m, ((v i m - v j m : ℤ) : ℂ) * z m := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro m _
          push_cast
          ring
        rw [← mul_sub, h1]
      rw [hsub, Complex.exp_eq_one_iff] at hexp
      obtain ⟨n, hn⟩ := hexp
      apply hzu
      refine ⟨n, ?_⟩
      have hn' : 2 * ↑Real.pi * Complex.I * (∑ m, ((v i m - v j m : ℤ) : ℂ) * z m)
          = 2 * ↑Real.pi * Complex.I * (n : ℂ) := by
        rw [hn]
        ring
      exact mul_left_cancel₀ Complex.two_pi_I_ne_zero hn'
    exact hpt (heq ▸ rfl)
  have hinj : Function.Injective (fun i : Fin k => charM M (v i)) := by
    intro i j hij
    by_contra hne
    exact hdist i j hne hij
  -- ### Step 2: the combination vanishes at every torus point of `ker M`
  have hbridge : ∀ z : Multiplicative (logKer M), ∑ i, cc i * charM M (v i) z = 0 := by
    intro z
    have hne : ∀ m, Complex.exp (2 * ↑Real.pi * Complex.I * (z.toAdd : Fin N → ℂ) m) ≠ 0 :=
      fun m => Complex.exp_ne_zero _
    have hker : ∀ j, ∏ m,
        (Complex.exp (2 * ↑Real.pi * Complex.I * (z.toAdd : Fin N → ℂ) m)) ^ (M j m) = 1 := by
      intro j
      obtain ⟨n, hn⟩ := z.toAdd.2 j
      rw [prod_exp_zpow, hn,
        show 2 * ↑Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    have hmain : ∑ i, cc i * ∏ m,
        (Complex.exp (2 * ↑Real.pi * Complex.I * (z.toAdd : Fin N → ℂ) m)) ^ (v i m) = 0 :=
      h0 _ hne hker
    calc ∑ i, cc i * charM M (v i) z
        = ∑ i, cc i * ∏ m,
            (Complex.exp (2 * ↑Real.pi * Complex.I * (z.toAdd : Fin N → ℂ) m)) ^ (v i m) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          rw [prod_exp_zpow]
          rfl
      _ = 0 := hmain
  -- ### Step 3: Dedekind's theorem
  have hLI : LinearIndependent ℂ (fun i : Fin k => ⇑(charM M (v i))) :=
    (linearIndependent_monoidHom (Multiplicative (logKer M)) ℂ).comp
      (fun i => charM M (v i)) hinj
  have hzero : (∑ i, cc i • (⇑(charM M (v i))) : Multiplicative (logKer M) → ℂ) = 0 := by
    funext z
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    exact hbridge z
  exact Fintype.linearIndependent_iff.mp hLI cc hzero

end Work.BW

end

/- SOURCE: Submission.Work.BW.span_mono -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-- The exponent vector of the monomial `mono N d b`: `X_{i,1}` gets exponent `b i` and `X_{i,0}`
gets exponent `d i - b i`. -/
noncomputable def expOf (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ) :
    (Fin (N + 1) × Fin 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v : Fin (N + 1) × Fin 2 =>
    if v.2 = 0 then d v.1 - b v.1 else b v.1

@[simp] lemma expOf_apply_zero (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ)
    (i : Fin (N + 1)) : expOf N d b (i, 0) = d i - b i := by
  rw [expOf, Finsupp.equivFunOnFinite_symm_apply_apply]
  simp

@[simp] lemma expOf_apply_one (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ)
    (i : Fin (N + 1)) : expOf N d b (i, 1) = b i := by
  rw [expOf, Finsupp.equivFunOnFinite_symm_apply_apply]
  simp

lemma expOf_eq_sum (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ) :
    expOf N d b = ∑ i : Fin (N + 1),
      (Finsupp.single (i, 1) (b i) + Finsupp.single (i, 0) (d i - b i)) := by
  rw [expOf, Finsupp.equivFunOnFinite_symm_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp [add_comm]

lemma mono_eq_monomial (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ) :
    mono N d b = MvPolynomial.monomial (expOf N d b) 1 := by
  rw [mono, expOf_eq_sum]
  have h1 : (∏ i : Fin (N + 1),
        MvPolynomial.X (i, 1) ^ (b i) * MvPolynomial.X (i, 0) ^ (d i - b i) : MR N)
      = ∏ i : Fin (N + 1),
          MvPolynomial.monomial
            (Finsupp.single (i, 1) (b i) + Finsupp.single (i, 0) (d i - b i)) 1 := by
    apply Finset.prod_congr rfl
    intro i _
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, mul_one]
  rw [h1, ← MvPolynomial.monomial_sum_one Finset.univ
    (fun i => Finsupp.single (i, 1) (b i) + Finsupp.single (i, 0) (d i - b i))]

lemma weight_expOf (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ)
    (hb : ∀ i, b i ≤ d i) : Finsupp.weight (mdeg N) (expOf N d b) = d := by
  ext i
  rw [weight_mdeg_apply, expOf_apply_zero, expOf_apply_one]
  exact Nat.sub_add_cancel (hb i)

/-- Given `m` of weighted degree `d`, the `X_{i,0}`-exponent of `m` is `d i` minus its
`X_{i,1}`-exponent. -/
lemma sub_eq_of_weight (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (m : (Fin (N + 1) × Fin 2) →₀ ℕ)
    (hm : Finsupp.weight (mdeg N) m = d) (i : Fin (N + 1)) : d i - m (i, 1) = m (i, 0) := by
  have h := DFunLike.congr_fun hm i
  rw [weight_mdeg_apply] at h
  omega

/-- The `X_{i,1}`-exponent of `m` is at most `d i` when `m` has weighted degree `d`. -/
lemma snd_le_of_weight (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (m : (Fin (N + 1) × Fin 2) →₀ ℕ)
    (hm : Finsupp.weight (mdeg N) m = d) (i : Fin (N + 1)) : m (i, 1) ≤ d i := by
  have h := DFunLike.congr_fun hm i
  rw [weight_mdeg_apply] at h
  omega

lemma expOf_surj (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (m : (Fin (N + 1) × Fin 2) →₀ ℕ)
    (hm : Finsupp.weight (mdeg N) m = d) : expOf N d (fun i => m (i, 1)) = m := by
  ext v
  show (if v.2 = 0 then d v.1 - m (v.1, 1) else m (v.1, 1)) = m v
  by_cases hv : v.2 = 0
  · rw [if_pos hv]
    have h2 : m v = m (v.1, 0) := by rw [← Prod.mk.eta (p := v), hv]
    rw [h2]
    exact sub_eq_of_weight N d m hm v.1
  · rw [if_neg hv]
    have hv1 : v.2 = 1 := Fin.eq_one_of_ne_zero v.2 hv
    have h2 : m v = m (v.1, 1) := by rw [← Prod.mk.eta (p := v), hv1]
    rw [h2]

/-- The monomials `mono N d b` with `bᵢ ≤ dᵢ` span the multihomogeneous piece `homPiece N d` of the coordinate ring of `(P¹)^{N+1}`: every monomial of multidegree `d` is `X^m` with `m(i,0) + m(i,1) = dᵢ`, i.e. `m = (bᵢ)` on the `X_{i,1}`-coordinates. -/
theorem span_mono (N : ℕ) (d : Fin (N + 1) →₀ ℕ) :
    homPiece N d = Submodule.span ℂ
      (Set.range (fun b : {b : Fin (N + 1) → ℕ // ∀ i, b i ≤ d i} => mono N d b.1)) := by
  have hpiece : homPiece N d = MvPolynomial.restrictSupport ℂ (homIndexSet d) := by
    change MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d = _
    rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
    rfl
  rw [hpiece, MvPolynomial.restrictSupport_eq_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have hmw : Finsupp.weight (mdeg N) m = d := hm
    refine Submodule.subset_span ⟨⟨fun i => m (i, 1), fun i => ?_⟩, ?_⟩
    · exact snd_le_of_weight N d m hmw i
    · show mono N d (fun i => m (i, 1)) = monomial m 1
      rw [mono_eq_monomial, expOf_surj N d m hmw]
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span
      ⟨expOf N d b.1, weight_expOf N d b.1 b.2, (mono_eq_monomial N d b.1).symm⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.eval_conePt_mono -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Evaluation of the monomial `mono N d b = ∏ᵢ X_{i,1}^{bᵢ}X_{i,0}^{dᵢ-bᵢ}` at the cone point `conePt N y` (which sends `X_{i,0} ↦ 1`, `X_{i,1} ↦ yᵢ`): the monomial character `∏ᵢ yᵢ^{bᵢ}`. -/
theorem eval_conePt_mono (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ) (y : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (conePt N y) (mono N d b) = ∏ i, y i ^ (b i) := by
  simp [mono, conePt]

end Work.BW

end

/- SOURCE: Submission.Work.BW.eval_mono_eq_of_rowLat -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! Evaluation of the monomial `mono N d b` at a cone point `conePt N y` is the character
`∏ᵢ yᵢ^{bᵢ}`; this is restated here so that the main lemma is self-contained (the sibling file
`Submission.Work.BW.eval_conePt_mono` is not imported). -/
lemma eval_conePt_mono_aux (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ)
    (y : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (conePt N y) (mono N d b) = ∏ i, y i ^ (b i) := by
  simp only [mono, map_prod]
  simp [conePt]

/-! ### The character `v ↦ ∏ᵢ zᵢ^{vᵢ}` is additive in the exponent -/

lemma prod_zpow_add_aux {N : ℕ} (z : Fin N → ℂ) (hz : ∀ i, z i ≠ 0) (a b : Fin N → ℤ) :
    ∏ i, z i ^ ((a + b) i) = (∏ i, z i ^ (a i)) * (∏ i, z i ^ (b i)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.add_apply, zpow_add₀ (hz i)]

lemma prod_zpow_zsmul_aux {N : ℕ} (z : Fin N → ℂ) (c : ℤ) (a : Fin N → ℤ) :
    ∏ i, z i ^ ((c • a) i) = (∏ i, z i ^ (a i)) ^ c := by
  rw [← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

/-- Distributing the character over a finite integer combination of rows. -/
lemma prod_zpow_sum_aux {N ρ : ℕ} (z : Fin N → ℂ) (hz : ∀ i, z i ≠ 0)
    (c : Fin ρ → ℤ) (M : Fin ρ → Fin N → ℤ) (s : Finset (Fin ρ)) :
    ∏ i, z i ^ ((∑ j ∈ s, c j • M j) i) = ∏ j ∈ s, (∏ i, z i ^ (M j i)) ^ (c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, prod_zpow_add_aux z hz,
          prod_zpow_zsmul_aux z (c a) (M a), ih]

/-- The character `v ↦ ∏ᵢ zᵢ^{vᵢ}` is trivial on the row lattice `rowLat M` whenever it is
trivial on each row `M j` (and the `zᵢ` are nonzero). -/
lemma prod_zpow_eq_one_of_mem_rowLat_aux {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (z : Fin N → ℂ)
    (hz : ∀ i, z i ≠ 0) (hker : ∀ j, ∏ i, z i ^ (M j i) = 1)
    {v : Fin N → ℤ} (hv : v ∈ rowLat N ρ M) :
    ∏ i, z i ^ (v i) = 1 := by
  rw [rowLat] at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℤ)).mp hv
  rw [← hc, prod_zpow_sum_aux z hz c M Finset.univ]
  simp [hker]

/-- Two monomials of multidegree `d` whose exponent vectors have the same `X_{0,1}`-exponent and whose torus parts differ by an element of the row lattice `rowLat M` define the same function on `ker M`: if `b 0 = b' 0` and `(bᵢ)_{i≥1} - (b'ᵢ)_{i≥1} ∈ rowLat M`, then for every torus point `y` of `ker M` (`yᵢ ≠ 0`, `∏ᵢ yᵢ^{M_{ji}} = 1`), `∏ᵢ yᵢ^{bᵢ} = ∏ᵢ yᵢ^{b'ᵢ}`. (Use `eval_conePt_mono`, which may be proved inline if the file `Submission.Work.BW.eval_conePt_mono` is not available.) -/
theorem eval_mono_eq_of_rowLat {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (d : Fin (N + 1) →₀ ℕ)
    (b b' : Fin (N + 1) → ℕ) (h0 : b 0 = b' 0)
    (hcl : (fun i : Fin N => (b i.succ : ℤ)) - (fun i : Fin N => (b' i.succ : ℤ)) ∈ rowLat N ρ M)
    (y : Fin (N + 1) → ℂ) (hy : ∀ i : Fin N, y i.succ ≠ 0)
    (hker : ∀ j, ∏ i : Fin N, (y i.succ) ^ (M j i) = 1) :
    MvPolynomial.eval (conePt N y) (mono N d b) = MvPolynomial.eval (conePt N y) (mono N d b') := by
  -- the `X_{0,1}`-exponent is `b 0 = b' 0`, so it suffices to compare the torus parts
  have h1 : ∏ i : Fin N, (fun i => y i.succ) i ^ ((b i.succ : ℤ) - (b' i.succ : ℤ)) = 1 := by
    simpa [Pi.sub_apply] using
      prod_zpow_eq_one_of_mem_rowLat_aux M (fun i => y i.succ) (fun i => hy i)
        (fun j => hker j) hcl
  have hbody : ∏ i : Fin N, y i.succ ^ b i.succ = ∏ i : Fin N, y i.succ ^ b' i.succ := by
    have h2 : ∏ i : Fin N, (fun i => y i.succ) i ^ (b i.succ : ℤ) =
        ∏ i : Fin N, (fun i => y i.succ) i ^ (b' i.succ : ℤ) := by
      calc ∏ i : Fin N, (fun i => y i.succ) i ^ (b i.succ : ℤ)
          = ∏ i : Fin N, (fun i => y i.succ) i ^
              ((b' i.succ : ℤ) + ((b i.succ : ℤ) - (b' i.succ : ℤ))) := by
            apply Finset.prod_congr rfl; intro i _; congr 1; ring
        _ = ∏ i : Fin N, (fun i => y i.succ) i ^ (b' i.succ : ℤ) *
              (fun i => y i.succ) i ^ ((b i.succ : ℤ) - (b' i.succ : ℤ)) := by
            apply Finset.prod_congr rfl; intro i _; rw [zpow_add₀ (hy i)]
        _ = (∏ i : Fin N, (fun i => y i.succ) i ^ (b' i.succ : ℤ)) *
              (∏ i : Fin N, (fun i => y i.succ) i ^ ((b i.succ : ℤ) - (b' i.succ : ℤ))) := by
            rw [Finset.prod_mul_distrib]
        _ = (∏ i : Fin N, (fun i => y i.succ) i ^ (b' i.succ : ℤ)) * 1 := by rw [h1]
        _ = ∏ i : Fin N, (fun i => y i.succ) i ^ (b' i.succ : ℤ) := by rw [mul_one]
    simpa using h2
  rw [eval_conePt_mono_aux, eval_conePt_mono_aux, Fin.prod_univ_succ, Fin.prod_univ_succ, h0, hbody]

end Work.BW

end

/- SOURCE: Submission.Work.BW.boxPts_eq_Icc -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The box of `boxPts` is exactly the product of integer intervals `∏ᵢ [0, mᵢ]`. -/
theorem boxPts_eq_Icc (N : ℕ) (m : Fin N → ℕ) :
    boxPts N m = Finset.Icc (0 : Fin N → ℤ) (fun i => (m i : ℤ)) := by
  ext b
  rw [boxPts, Finset.mem_image, Pi.Icc_eq, Fintype.mem_piFinset]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    rw [Finset.mem_Icc]
    have hci := Finset.mem_pi.mp hc i (Finset.mem_univ i)
    rw [Finset.mem_range] at hci
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ hci)⟩
  · intro h
    refine ⟨fun i _ => (b i).toNat, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro i _
      rw [Finset.mem_range, Nat.lt_succ_iff, Int.toNat_le]
      exact (Finset.mem_Icc.mp (h i)).2
    · funext i
      exact Int.toNat_of_nonneg (Finset.mem_Icc.mp (h i)).1

end Work.BW

end

/- SOURCE: Submission.Work.BW.torPart_image_filter_degBox -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Membership in the exponent box `degBox N d`: the exponent vectors `b` with `b i ≤ d i`
for every `i`. -/
lemma mem_degBox {N : ℕ} (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ) :
    b ∈ degBox N d ↔ ∀ i, b i ≤ d i := by
  classical
  rw [degBox, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    have hci : c i (Finset.mem_univ i) < d i + 1 := by
      have := Finset.mem_pi.mp hc i (Finset.mem_univ i)
      rwa [Finset.mem_range] at this
    exact Nat.le_of_lt_succ hci
  · intro h
    refine ⟨fun i _ => b i, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro i _
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (h i)
    · rfl

/-- Membership in the lattice box `boxPts N m`: the lattice points `z` with
`0 ≤ z i ≤ m i` for every `i`. -/
lemma mem_boxPts {N : ℕ} (m : Fin N → ℕ) (z : Fin N → ℤ) :
    z ∈ boxPts N m ↔ ∀ i, 0 ≤ z i ∧ z i ≤ m i := by
  classical
  rw [boxPts, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    have hci : c i (Finset.mem_univ i) < m i + 1 := by
      have := Finset.mem_pi.mp hc i (Finset.mem_univ i)
      rwa [Finset.mem_range] at this
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ hci)⟩
  · intro h
    refine ⟨fun i _ => (z i).toNat, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro i _
      rw [Finset.mem_range, Nat.lt_succ_iff, Int.toNat_le]
      exact (h i).2
    · funext i
      exact Int.toNat_of_nonneg (h i).1

theorem torPart_image_filter_degBox {N : ℕ} (d : Fin (N + 1) →₀ ℕ) :
    (((degBox N d).filter (fun b => b 0 = 0)).image (fun b => torPart b))
      = boxPts N (fun i => d i.succ) := by
  classical
  ext z
  rw [Finset.mem_image, mem_boxPts]
  constructor
  · rintro ⟨b, hb, rfl⟩ i
    rw [Finset.mem_filter] at hb
    obtain ⟨hbdeg, _⟩ := hb
    have hb' := (mem_degBox d b).mp hbdeg
    exact ⟨Int.natCast_nonneg _, by
      show ((b i.succ : ℕ) : ℤ) ≤ ((fun i => d i.succ) i : ℤ)
      exact_mod_cast hb' i.succ⟩
  · intro h
    refine ⟨Fin.cons 0 (fun i => (z i).toNat), ?_, ?_⟩
    · rw [Finset.mem_filter, mem_degBox]
      refine ⟨?_, Fin.cons_zero _ _⟩
      intro i
      induction i using Fin.cases with
      | zero => simp
      | succ j =>
          rw [Fin.cons_succ, Int.toNat_le]
          exact (h j).2
    · funext i
      rw [torPart, Fin.cons_succ]
      exact Int.toNat_of_nonneg (h i).1

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_fib_true -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-- `fibImg` splits as the number of possible values of `b 0` times the number of classes of the
torus part realized in the box: `b 0` and the exponents `bᵢ`, `i ≥ 1`, vary independently over
the exponent box `∏ᵢ [0, dᵢ]`, and the class `clsOf N ρ M (torPart b)` depends only on the
latter.  Note that the `b 0 = 0` slice already realizes every class. -/
private theorem bwLocal783_fibImg_eq_succ_mul_clsImg {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ)
    (M : Fin ρ → Fin N → ℤ) :
    fibImg N ρ d M = (d 0 + 1) * clsImg N ρ d M := by
  classical
  unfold fibImg clsImg
  have hprod : (degBox N d).image (fun b => (b 0, clsOf N ρ M (torPart b)))
      = (Finset.range (d 0 + 1)) ×ˢ
          (((degBox N d).filter (fun b => b 0 = 0)).image
            (fun b => clsOf N ρ M (torPart b))) := by
    ext p
    rw [Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_range]
        have h := (mem_degBox d b).mp hb 0
        omega
      · rw [Finset.mem_image]
        refine ⟨Function.update b 0 0, ?_, ?_⟩
        · rw [Finset.mem_filter]
          constructor
          · rw [mem_degBox]
            intro i
            rw [Function.update_apply]
            by_cases hi : i = 0
            · subst hi
              rw [if_pos rfl]
              exact Nat.zero_le _
            · rw [if_neg hi]
              exact (mem_degBox d b).mp hb i
          · rw [Function.update_apply, if_pos rfl]
        · have htor : torPart (Function.update b 0 0) = torPart b := by
            funext i
            show ((Function.update b 0 0 i.succ : ℕ) : ℤ) = ((b i.succ : ℕ) : ℤ)
            rw [Function.update_of_ne (Fin.succ_ne_zero i) (0 : ℕ) b]
          exact congrArg (clsOf N ρ M) htor
    · rintro ⟨ha, hb2⟩
      rw [Finset.mem_image] at hb2
      obtain ⟨b, hb, hbc⟩ := hb2
      rw [Finset.mem_filter] at hb
      obtain ⟨hbdeg, _⟩ := hb
      rw [Finset.mem_range] at ha
      refine ⟨Function.update b 0 p.1, ?_, ?_⟩
      · rw [mem_degBox]
        intro i
        rw [Function.update_apply]
        by_cases hi : i = 0
        · subst hi
          rw [if_pos rfl]
          omega
        · rw [if_neg hi]
          exact (mem_degBox d b).mp hbdeg i
      · refine Prod.ext ?_ ?_
        · rw [Function.update_apply, if_pos rfl]
        · have htor : torPart (Function.update b 0 p.1) = torPart b := by
            funext i
            show ((Function.update b 0 p.1 i.succ : ℕ) : ℤ) = ((b i.succ : ℕ) : ℤ)
            rw [Function.update_of_ne (Fin.succ_ne_zero i) p.1 b]
          rw [htor, hbc]
  rw [hprod, Finset.card_product, Finset.card_range]

/-- Counting the classes of the torus part of the exponent box mod `𝒵`: the exponent vectors
`b ∈ degBox N d` with `b 0 = 0` correspond bijectively to the lattice box `∏ᵢ [0, d_{i+1}]`,
whose class count is `boxClassCount N ρ M (fun i => d i.succ)`. -/
private theorem bwLocal783_clsImg_eq_boxClassCount_aux {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ)
    (M : Fin ρ → Fin N → ℤ) :
    clsImg N ρ d M = boxClassCount N ρ M (fun i => d i.succ) := by
  classical
  unfold clsImg boxClassCount
  have h1 : (((degBox N d).filter (fun b => b 0 = 0)).image
        (fun b => clsOf N ρ M (torPart b)))
      = ((((degBox N d).filter (fun b => b 0 = 0)).image (fun b => torPart b))).image
          (clsOf N ρ M) := by
    rw [Finset.image_image]
    rfl
  have h2 : ((((degBox N d).filter (fun b => b 0 = 0)).image (fun b => torPart b))).image
        (clsOf N ρ M)
      = (boxPts N (fun i => d i.succ)).image
          (fun b => (Submodule.Quotient.mk b : (Fin N → ℤ) ⧸ rowLat N ρ M)) := by
    rw [torPart_image_filter_degBox d]
    rfl
  rw [h1, h2]

/-- Counting the fibers of the exponent box: the number of pairs `(b 0, class of the torus part mod 𝒵)` realized by exponent vectors `b` with `bᵢ ≤ dᵢ` is `(d₀+1) · boxClassCount`.

(`fibImg` is the cardinality of the image of `degBox N d` under `b ↦ (b 0, clsOf N ρ M (torPart b))`; the classes of the torus part are exactly the classes of the box `∏ᵢ[0,d_{i+1}]` counted by `boxClassCount`, and `b 0` ranges freely over `0,…,d 0`.) -/
theorem card_fib_true {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ) :
    fibImg N ρ d M = (d 0 + 1) * boxClassCount N ρ M (fun i => d i.succ) := by
  rw [bwLocal783_fibImg_eq_succ_mul_clsImg, bwLocal783_clsImg_eq_boxClassCount_aux]

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_fib_false -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Membership in the exponent box `degBox N d`: the exponent vectors with `bᵢ ≤ dᵢ`. -/
lemma bwDuplicate784_mem_degBox {N : ℕ} {d : Fin (N + 1) →₀ ℕ} {b : Fin (N + 1) → ℕ} :
    b ∈ degBox N d ↔ ∀ i, b i ≤ d i := by
  unfold degBox
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, hcb⟩ i
    have h1 : c i (Finset.mem_univ i) ∈ Finset.range (d i + 1) :=
      (Finset.mem_pi.mp hc) i (Finset.mem_univ i)
    rw [Finset.mem_range] at h1
    rw [← congr_fun hcb i]
    exact Nat.lt_succ_iff.mp h1
  · intro hb
    refine ⟨fun i _ => b i, ?_, rfl⟩
    rw [Finset.mem_pi]
    intro i _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact hb i

/-- Membership in the box `boxPts N m`: the lattice points whose coordinates lie in `[0, mᵢ]`. -/
lemma bwDuplicate784_mem_boxPts {N : ℕ} {m : Fin N → ℕ} {x : Fin N → ℤ} :
    x ∈ boxPts N m ↔ ∀ i, 0 ≤ x i ∧ x i ≤ (m i : ℤ) := by
  rw [boxPts_eq_Icc, Finset.mem_Icc]
  constructor
  · intro h i
    exact ⟨h.1 i, h.2 i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

/-- The exponent vectors with `b 0 = 0` and `bᵢ ≤ dᵢ`, read on their torus part `(b_{i+1})`,
are exactly the lattice points of the box `∏ᵢ [0, d_{i+1}]`. -/
lemma image_torPart_filter_degBox (N : ℕ) (d : Fin (N + 1) →₀ ℕ) :
    ((degBox N d).filter (fun b => b 0 = 0)).image (fun b => torPart b) =
      boxPts N (fun i => d i.succ) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, bwDuplicate784_mem_boxPts]
  constructor
  · rintro ⟨b, ⟨hb, _⟩, hbx⟩ i
    rw [← hbx]
    show 0 ≤ (b i.succ : ℤ) ∧ (b i.succ : ℤ) ≤ (d i.succ : ℤ)
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (bwDuplicate784_mem_degBox.mp hb) i.succ⟩
  · intro hx
    refine ⟨(Fin.cons 0 (fun i : Fin N => (x i).toNat) : Fin (N + 1) → ℕ), ⟨?_, ?_⟩, ?_⟩
    · rw [bwDuplicate784_mem_degBox, Fin.forall_fin_succ]
      exact ⟨by rw [Fin.cons_zero]; exact Nat.zero_le _, fun j => by
        rw [Fin.cons_succ]
        exact Int.toNat_le.mpr (hx j).2⟩
    · exact Fin.cons_zero _ _
    · funext i
      show ((Fin.cons (0 : ℕ) (fun i : Fin N => (x i).toNat) : Fin (N + 1) → ℕ) i.succ : ℤ) = x i
      rw [Fin.cons_succ]
      exact Int.toNat_of_nonneg (hx i).1

/-- Counting the classes of the torus box as exponent vectors: the number of classes modulo `𝒵` of the points `(bᵢ)_{i≥1}` with `b 0 = 0` and `bᵢ ≤ dᵢ` is `boxClassCount N ρ M (fun i => d i.succ)`.

(`clsImg` is the cardinality of the image of `{b ∈ degBox N d | b 0 = 0}` under `b ↦ clsOf N ρ M (torPart b)`; these exponent vectors correspond bijectively to the box points `∏ᵢ[0,d_{i+1}]` of `boxPts`, whose class count is `boxClassCount`.) -/
theorem card_fib_false {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ) :
    clsImg N ρ d M = boxClassCount N ρ M (fun i => d i.succ) := by
  classical
  have h : ((degBox N d).filter (fun b => b 0 = 0)).image
        (fun b => (Submodule.Quotient.mk (torPart b) : (Fin N → ℤ) ⧸ rowLat N ρ M)) =
      (boxPts N (fun i => d i.succ)).image
        (fun v => (Submodule.Quotient.mk v : (Fin N → ℤ) ⧸ rowLat N ρ M)) := by
    rw [← image_torPart_filter_degBox N d, Finset.image_image]
    apply Finset.image_congr
    intro b _
    rfl
  simp only [clsImg, boxClassCount, clsOf]
  rw [h]

end Work.BW

end

/- SOURCE: Submission.Work.BW.mono_mem_homPiece -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-- The multidegree weight of the `i`-th factor is the basis vector `eᵢ = Finsupp.single i 1`
(both `X_{i0}` and `X_{i1}` have weight `eᵢ`), and the `i`-th coordinate of `d` is `d i`, so `d`
is the `ℕ`-linear combination `∑ᵢ dᵢ · eᵢ`. -/
private lemma bwLocal785_sum_smul_single_eq (N : ℕ) (d : Fin (N + 1) →₀ ℕ) :
    (∑ i : Fin (N + 1), d i • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ)) = d := by
  ext j
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Finsupp.single_eq_of_ne ?_]
    · simp
    · exact fun h => hij h.symm
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The monomial `∏ᵢ X_{i,1}^{bᵢ}X_{i,0}^{dᵢ-bᵢ}` is multihomogeneous of multidegree `d` whenever `bᵢ ≤ dᵢ` for all `i` (each factor is weighted homogeneous of weight `bᵢ·eᵢ + (dᵢ-bᵢ)·eᵢ = dᵢ·eᵢ`). -/
theorem mono_mem_homPiece (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ)
    (hb : ∀ i, b i ≤ d i) : mono N d b ∈ homPiece N d := by
  rw [homPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  -- Each factor `X_{i,1}^{bᵢ} · X_{i,0}^{dᵢ-bᵢ}` has multidegree `(bᵢ + (dᵢ - bᵢ)) · eᵢ = dᵢ · eᵢ`.
  have hprod : MvPolynomial.IsWeightedHomogeneous (mdeg N)
      ((∏ i : Fin (N + 1),
        MvPolynomial.X (i,1) ^ (b i) * MvPolynomial.X (i,0) ^ (d i - b i)) : MR N)
      (∑ i : Fin (N + 1), d i • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ)) :=
    MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
      (fun i : Fin (N + 1) =>
        (MvPolynomial.X (i,1) ^ (b i) * MvPolynomial.X (i,0) ^ (d i - b i) : MR N))
      (fun i : Fin (N + 1) => d i • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ))
      (by
        intro i _
        have hX1 : MvPolynomial.IsWeightedHomogeneous (mdeg N)
            ((MvPolynomial.X (i,1) : MR N) ^ (b i))
            (b i • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ)) := by
          simpa [mdeg] using
            (MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N) (i,1)).pow (b i)
        have hX0 : MvPolynomial.IsWeightedHomogeneous (mdeg N)
            ((MvPolynomial.X (i,0) : MR N) ^ (d i - b i))
            ((d i - b i) • (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ)) := by
          simpa [mdeg] using
            (MvPolynomial.isWeightedHomogeneous_X (R := ℂ) (mdeg N) (i,0)).pow (d i - b i)
        have h := hX1.mul hX0
        rw [← add_nsmul, Nat.add_sub_of_le (hb i)] at h
        exact h)
  rw [bwLocal785_sum_smul_single_eq] at hprod
  simpa [mono] using hprod

end Work.BW

end

/- SOURCE: Submission.Work.BW.finrank_subIdeal_true -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

noncomputable section

/-!
# The Hilbert function of the closure of `G' = G_a × ker 𝒵`

We compute the dimension of the multidegree-`d` piece of the coordinate ring of the closure of
`G' = G_a × ker 𝒵` in `(P¹)^{N+1}` (i.e. of `MR N ⧸ subIdeal N ρ true M`, where
`𝒵 = rowLat N ρ M` is spanned by the rows of `M`).

The piece `homPiece N d` is spanned by the monomials `mono N d b` with `bᵢ ≤ dᵢ`; the monomial
`mono N d b` restricts to the function `(u, y) ↦ u^{b₀} · ∏ᵢ yᵢ^{bᵢ}` on `G'`.  Two such
monomials restrict to the same function exactly when `b₀ = b'₀` and the torus parts `(bᵢ)_{i≥1}`
differ by an element of `𝒵`; and monomials with pairwise different fibers are linearly independent
(separate the `u`-powers by a polynomial argument, then use Dedekind independence of the
characters of `ker 𝒵`).  Hence the graded piece has dimension equal to the number of fibers
realized by the exponent box, namely `(d 0 + 1) · boxClassCount`.
-/

/-- Elements of `subIdeal N ρ true M` vanish at the cone point over any point of
`G' = G_a × ker 𝒵`. -/
theorem subIdeal_vanish_true {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) {y : Fin (N + 1) → ℂ}
    (hy : InSub N ρ true M y) {F : MR N} (hF : F ∈ subIdeal N ρ true M) :
    MvPolynomial.eval (conePt N y) F = 0 := by
  have hle : subIdeal N ρ true M ≤ RingHom.ker (MvPolynomial.eval (conePt N y)) := by
    rw [subIdeal, Ideal.span_le]
    rintro G ⟨-, hGy⟩
    simpa using hGy y hy
  simpa using hle hF

/-- A polynomial in one variable over `ℂ` which vanishes identically has all coefficients zero. -/
theorem coeff_zero_of_sum_pow {n : ℕ} (a : Fin n → ℂ)
    (h : ∀ u : ℂ, ∑ k : Fin n, a k * u ^ (k : ℕ) = 0) : ∀ k, a k = 0 := by
  classical
  have hP : (∑ k : Fin n, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ) : Polynomial ℂ) = 0 := by
    refine Polynomial.funext (fun u => ?_)
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero]
    rw [Finset.sum_congr rfl (fun k _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow])]
    exact h u
  intro k
  have hcoeff : (∑ j : Fin n, a j * (if (k : ℕ) = (j : ℕ) then 1 else 0)) = 0 := by
    have h1 : (Polynomial.lcoeff ℂ (k : ℕ))
        (∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)) = 0 := by
      rw [hP, map_zero]
    rw [map_sum] at h1
    simpa only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using h1
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro j _ hjk
    have hne : (k : ℕ) ≠ (j : ℕ) := fun hh => hjk (Fin.ext hh.symm)
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The generalisation of `char_linearIndependent` to an arbitrary finite index type. -/
theorem char_linearIndependent_fintype {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M)
    {ι : Type*} [Fintype ι] (v : ι → Fin N → ℤ)
    (hv : ∀ i j, i ≠ j → ¬ ∃ c : Fin ρ → ℤ, ∀ m, v i m - v j m = ∑ r, c r * M r m)
    (cc : ι → ℂ)
    (h0 : ∀ y : Fin N → ℂ, (∀ i, y i ≠ 0) → (∀ j, ∏ i, y i ^ (M j i) = 1) →
        ∑ i, cc i * ∏ m, y m ^ (v i m) = 0) :
    ∀ i, cc i = 0 := by
  classical
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  set v' : Fin (Fintype.card ι) → Fin N → ℤ := fun j => v (e.symm j) with hv'
  set cc' : Fin (Fintype.card ι) → ℂ := fun j => cc (e.symm j) with hcc'
  have hv'eq : ∀ i j, i ≠ j →
      ¬ ∃ c : Fin ρ → ℤ, ∀ m, v' i m - v' j m = ∑ r, c r * M r m := by
    intro i j hij
    exact hv (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
  have h0' : ∀ y : Fin N → ℂ, (∀ i, y i ≠ 0) → (∀ j, ∏ i, y i ^ (M j i) = 1) →
      ∑ i : Fin (Fintype.card ι), cc' i * ∏ m, y m ^ (v' i m) = 0 := by
    intro y hy hyk
    have hsum := Fintype.sum_equiv e (fun i : ι => cc i * ∏ m, y m ^ (v i m))
      (fun j : Fin (Fintype.card ι) => cc' j * ∏ m, y m ^ (v' j m))
      (fun i => by simp [hcc', hv'])
    rw [← hsum]
    exact h0 y hy hyk
  have hfin := char_linearIndependent M hM v' hv'eq cc' h0'
  intro i
  simpa [hcc', hv', he] using hfin (e i)

/-- Two monomials of multidegree `d` whose exponent vectors have the same `X_{0,1}`-exponent and
whose torus parts have the same class modulo `𝒵 = rowLat M` differ by an element of the vanishing
ideal `subIdeal N ρ true M`. -/
theorem mono_sub_mem_subIdeal_true {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (b b' : Fin (N + 1) → ℕ) (hb : ∀ i, b i ≤ d i) (hb' : ∀ i, b' i ≤ d i)
    (h0 : b 0 = b' 0) (hcl : clsOf N ρ M (torPart b) = clsOf N ρ M (torPart b')) :
    mono N d b - mono N d b' ∈ subIdeal N ρ true M := by
  refine Ideal.subset_span ⟨⟨d, ?_⟩, ?_⟩
  · exact Submodule.sub_mem _ (mono_mem_homPiece N d b hb) (mono_mem_homPiece N d b' hb')
  · intro y hy
    have hrow : (fun i : Fin N => (b i.succ : ℤ)) - (fun i : Fin N => (b' i.succ : ℤ)) ∈
        rowLat N ρ M :=
      (Submodule.Quotient.eq (rowLat N ρ M)).mp hcl
    rw [map_sub, eval_mono_eq_of_rowLat M d b b' h0 hrow y hy.2.1 hy.2.2, sub_self]

/-- The value of `mono N d b` at the cone point over `(u, t)` (with `u` the `G_a`-coordinate and
`t` the torus coordinates). -/
theorem eval_mono_cons_torPart (N : ℕ) (d : Fin (N + 1) →₀ ℕ) (b : Fin (N + 1) → ℕ)
    (u : ℂ) (t : Fin N → ℂ) :
    MvPolynomial.eval (conePt N (Fin.cons u t)) (mono N d b)
      = u ^ (b 0) * ∏ m : Fin N, t m ^ (torPart b m) := by
  rw [eval_conePt_mono, Fin.prod_univ_succ, Fin.cons_zero]
  congr 1

/-- If a finite family of vectors of `V` is linearly independent modulo `I'` and its image spans
`V ⧸ I'`, then `V ⧸ I'` has dimension `Fintype.card ι`. -/
theorem finrank_quot_eq_card_of_fam {V : Type*} [AddCommGroup V] [Module ℂ V]
    (I' : Submodule ℂ V) {ι : Type*} [Fintype ι] (x : ι → V)
    (hind : ∀ g : ι → ℂ, (∑ i, g i • x i) ∈ I' → ∀ i, g i = 0)
    (hspan : ⊤ ≤ Submodule.span ℂ
      (Set.range (fun i => (Submodule.mkQ I') (x i)))) :
    Module.finrank ℂ (V ⧸ I') = Fintype.card ι := by
  have hi : LinearIndependent ℂ (fun i => (Submodule.mkQ I') (x i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (Submodule.mkQ I') (∑ i, g i • x i)
        = ∑ i, g i • (Submodule.mkQ I') (x i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_smul])
    have hker : (Submodule.mkQ I') (∑ i, g i • x i) = 0 := by rw [hsum, hg]
    have hg' : (∑ i, g i • x i) ∈ I' := by
      rw [← Submodule.ker_mkQ I']
      exact LinearMap.mem_ker.mpr hker
    exact hind g hg'
  exact Module.finrank_eq_card_basis (Module.Basis.mk hi hspan)

/-- Spanning a submodule by a family is the same as spanning it by the coerced family in the
ambient module. -/
theorem span_range_subtype_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (p : Submodule ℂ M)
    {ι : Type*} (x : ι → p) (h : p = Submodule.span ℂ (Set.range fun i => (x i : M))) :
    (⊤ : Submodule ℂ p) = Submodule.span ℂ (Set.range x) := by
  refine le_antisymm ?_ le_top
  intro v _
  have hv : (v : M) ∈ Submodule.map (Submodule.subtype p) (Submodule.span ℂ (Set.range x)) := by
    rw [Submodule.map_span]
    have himg : (Submodule.subtype p) '' Set.range x = Set.range fun i => (x i : M) := by
      ext y
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨x i, ⟨i, rfl⟩, rfl⟩
    rw [himg, ← h]
    exact v.2
  rw [Submodule.mem_map] at hv
  obtain ⟨w, hw, hwv⟩ := hv
  have hwv' : w = v := Subtype.ext hwv
  rwa [hwv'] at hw

/-- Two elements of `homPiece N d` whose ambient difference lies in the vanishing ideal define the
same class modulo `I ⊓ homPiece N d`. -/
theorem mkQ_eq_of_sub_mem_subIdeal {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ)
    (M : Fin ρ → Fin N → ℤ) (u v : homPiece N d)
    (h : ((u : MR N)) - ((v : MR N)) ∈ subIdeal N ρ true M) :
    (Submodule.mkQ (Submodule.comap (homPiece N d).subtype
        ((subIdeal N ρ true M).restrictScalars ℂ))) u
      = (Submodule.mkQ (Submodule.comap (homPiece N d).subtype
        ((subIdeal N ρ true M).restrictScalars ℂ))) v := by
  have hmem : u - v ∈ Submodule.comap (homPiece N d).subtype
      ((subIdeal N ρ true M).restrictScalars ℂ) := by
    rw [Submodule.mem_comap]
    exact h
  have hzero : (Submodule.mkQ (Submodule.comap (homPiece N d).subtype
      ((subIdeal N ρ true M).restrictScalars ℂ))) (u - v) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hmem
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- The Hilbert function of the coordinate ring of the closure of `G' = G_a × ker 𝒵` in multidegree `d`: the ray section `(R/I)_d` has dimension `(d₀+1) · #(classes of the box ∏ᵢ[0,d_{i+1}] mod 𝒵)`.

The graded piece is `homPiece N d ⧸ (I ⊓ homPiece N d)` with `I = subIdeal N ρ true M`, i.e. `Submodule.comap (homPiece N d).subtype (I.restrictScalars ℂ)`.

Route (hints): every `F ∈ homPiece N d` lies in the span of the monomials `mono N d b` with `bᵢ ≤ dᵢ` (`span_mono`, import `Submission.Work.BW.span_mono` if available); monomials whose exponent vectors have the same fiber `(b 0, class of (bᵢ)_{i≥1} mod rowLat M)` define the same function on `ker M` (`eval_mono_eq_of_rowLat`); the functions of distinct fibers are linearly independent (group by the `X_{0,1}`-power and apply `char_linearIndependent` to the torus part, using that the monomials `y₀ ↦ y₀^k` are independent). Hence the quotient has dimension equal to the number of fibers realized in the box, namely `(d 0 + 1) * boxClassCount` (`card_fib_true`). -/
theorem finrank_subIdeal_true {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (hM : PrimSys M) :
    Module.finrank ℂ (homPiece N d ⧸ Submodule.comap (homPiece N d).subtype
        ((subIdeal N ρ true M).restrictScalars ℂ))
      = (d 0 + 1) * boxClassCount N ρ M (fun i => d i.succ) := by
  classical
  -- ### The fibers realized by the exponent box
  set fibSet : Finset (ℕ × ((Fin N → ℤ) ⧸ rowLat N ρ M)) :=
    (degBox N d).image (fun b => (b 0, clsOf N ρ M (torPart b))) with hfibSet
  have hch : ∀ f : ↥fibSet, ∃ b : Fin (N + 1) → ℕ, b ∈ degBox N d ∧
      (b 0, clsOf N ρ M (torPart b)) = f.1 := fun f => Finset.mem_image.mp f.2
  set rep : ↥fibSet → Fin (N + 1) → ℕ := fun f => Classical.choose (hch f) with hrep
  have hrep_mem : ∀ f : ↥fibSet, rep f ∈ degBox N d :=
    fun f => (Classical.choose_spec (hch f)).1
  have hrep_fib : ∀ f : ↥fibSet, (rep f 0, clsOf N ρ M (torPart (rep f))) = f.1 :=
    fun f => (Classical.choose_spec (hch f)).2
  have hrep_le : ∀ f : ↥fibSet, ∀ i, rep f i ≤ d i :=
    fun f i => (mem_degBox d (rep f)).mp (hrep_mem f) i
  -- ### the representative monomials
  set xmonoK : ↥fibSet → homPiece N d :=
    fun f => ⟨mono N d (rep f), mono_mem_homPiece N d (rep f) (hrep_le f)⟩ with hxmonoK
  -- ### the graded piece
  set I' : Submodule ℂ (homPiece N d) :=
    Submodule.comap (homPiece N d).subtype ((subIdeal N ρ true M).restrictScalars ℂ) with hI'
  -- ### the `X_{0,1}`-exponent attached to a fiber
  have hklt : ∀ f : ↥fibSet, rep f 0 < d 0 + 1 :=
    fun f => Nat.lt_succ_of_le (hrep_le f 0)
  set kOf : ↥fibSet → Fin (d 0 + 1) := fun f => ⟨rep f 0, hklt f⟩ with hkOf
  have hkOf_val : ∀ f : ↥fibSet, (kOf f : ℕ) = rep f 0 := fun f => rfl
  -- ### independence of the representative monomials modulo `I'`
  have hind : ∀ g : ↥fibSet → ℂ, (∑ f, g f • xmonoK f) ∈ I' → ∀ f, g f = 0 := by
    intro g hg
    have hG : (∑ f, g f • mono N d (rep f)) ∈ subIdeal N ρ true M := by
      have hcoe : (homPiece N d).subtype (∑ f, g f • xmonoK f)
          = ∑ f, g f • mono N d (rep f) := by
        change ((∑ f, g f • xmonoK f : homPiece N d) : MR N)
          = ∑ f, g f • mono N d (rep f)
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Submodule.coe_smul, hxmonoK]
      rw [hI', Submodule.mem_comap] at hg
      rwa [hcoe] at hg
    -- evaluation at the points `y = (u, t)` of `G'`
    have key : ∀ t : Fin N → ℂ, (∀ i, t i ≠ 0) → (∀ j, ∏ i, t i ^ (M j i) = 1) →
        ∀ k : Fin (d 0 + 1),
          (∑ f ∈ Finset.univ.filter (fun f : ↥fibSet => kOf f = k),
            g f * ∏ m, t m ^ (torPart (rep f) m)) = 0 := by
      intro t ht hker k
      have hpoly : ∀ u : ℂ,
          (∑ k' : Fin (d 0 + 1),
            (∑ f ∈ Finset.univ.filter (fun f : ↥fibSet => kOf f = k'),
              g f * ∏ m, t m ^ (torPart (rep f) m)) * u ^ (k' : ℕ)) = 0 := by
        intro u
        set y : Fin (N + 1) → ℂ := Fin.cons u t with hy
        have hyIS : InSub N ρ true M y := by
          refine ⟨?_, ?_, ?_⟩
          · intro h
            exact absurd h (by decide)
          · intro i
            simpa [hy] using ht i
          · intro j
            simpa [hy] using hker j
        have h0 : MvPolynomial.eval (conePt N y) (∑ f, g f • mono N d (rep f)) = 0 :=
          subIdeal_vanish_true M hyIS hG
        have hev : MvPolynomial.eval (conePt N y) (∑ f, g f • mono N d (rep f))
            = ∑ f : ↥fibSet, g f * u ^ (rep f 0) * ∏ m, t m ^ (torPart (rep f) m) := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [MvPolynomial.smul_eval, hy, eval_mono_cons_torPart]
          ring
        rw [hev] at h0
        have hgroup : (∑ k' : Fin (d 0 + 1),
              (∑ f ∈ Finset.univ.filter (fun f : ↥fibSet => kOf f = k'),
                g f * ∏ m, t m ^ (torPart (rep f) m)) * u ^ (k' : ℕ))
            = ∑ f : ↥fibSet, g f * u ^ (rep f 0) *
                ∏ m, t m ^ (torPart (rep f) m) := by
          rw [← Finset.sum_fiberwise (s := Finset.univ) (g := kOf)
            (f := fun f : ↥fibSet => g f * u ^ (rep f 0) *
              ∏ m, t m ^ (torPart (rep f) m))]
          refine Finset.sum_congr rfl (fun k' _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun f hf => ?_)
          have hk : rep f 0 = (k' : ℕ) := by
            rw [← hkOf_val f]
            exact congrArg Fin.val (Finset.mem_filter.mp hf).2
          rw [hk]
          ring
        rw [hgroup]
        exact h0
      exact coeff_zero_of_sum_pow (fun k' : Fin (d 0 + 1) =>
        ∑ f ∈ Finset.univ.filter (fun f : ↥fibSet => kOf f = k'),
          g f * ∏ m, t m ^ (torPart (rep f) m)) hpoly k
    -- ### separate the `X_{0,1}`-block by Dedekind independence of the torus characters
    have hblock : ∀ k : Fin (d 0 + 1), ∀ f : ↥fibSet, kOf f = k → g f = 0 := by
      intro k f0 hf0
      have hcc : ∀ i : {f : ↥fibSet // kOf f = k}, g i.1 = 0 := by
        refine char_linearIndependent_fintype M hM
          (fun i : {f : ↥fibSet // kOf f = k} => torPart (rep i.1)) ?_ (fun i => g i.1) ?_
        · intro i j hij hcon
          obtain ⟨c, hc⟩ := hcon
          have hmem : torPart (rep i.1) - torPart (rep j.1) ∈ rowLat N ρ M := by
            have hfun : torPart (rep i.1) - torPart (rep j.1) = ∑ r, c r • M r := by
              funext m
              simpa using hc m
            rw [hfun]
            exact Submodule.sum_mem _ (fun r _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r)))
          have hcls : clsOf N ρ M (torPart (rep i.1)) = clsOf N ρ M (torPart (rep j.1)) :=
            (Submodule.Quotient.eq (rowLat N ρ M)).mpr hmem
          have hfj : i.1 = j.1 := by
            refine Subtype.ext ?_
            rw [← hrep_fib i.1, ← hrep_fib j.1]
            refine Prod.ext ?_ hcls
            have h1 : (kOf i.1 : ℕ) = (kOf j.1 : ℕ) := by rw [i.2, j.2]
            rw [← hkOf_val i.1, ← hkOf_val j.1]
            exact h1
          exact hij (Subtype.ext hfj)
        · intro y hy hyk
          have hk0 := key y hy hyk k
          rw [← hk0]
          exact (Finset.sum_subtype
            (s := Finset.univ.filter (fun f : ↥fibSet => kOf f = k))
            (p := fun f : ↥fibSet => kOf f = k)
            (fun x => by simp)
            (fun f => g f * ∏ m, y m ^ (torPart (rep f) m))).symm
      exact hcc ⟨f0, hf0⟩
    intro f0
    exact hblock (kOf f0) f0 rfl
  -- ### the representative monomials span modulo `I'`
  have hspan : ⊤ ≤ Submodule.span ℂ
      (Set.range (fun f : ↥fibSet => (Submodule.mkQ I') (xmonoK f))) := by
    set g0 : {b : Fin (N + 1) → ℕ // ∀ i, b i ≤ d i} → ↥fibSet :=
      fun b => ⟨(b.1 0, clsOf N ρ M (torPart b.1)),
        Finset.mem_image.mpr ⟨b.1, (mem_degBox d b.1).mpr b.2, rfl⟩⟩ with hg0
    set xb : {b : Fin (N + 1) → ℕ // ∀ i, b i ≤ d i} → homPiece N d :=
      fun b => ⟨mono N d b.1, mono_mem_homPiece N d b.1 b.2⟩ with hxb
    -- the monomials of the box span `homPiece N d`
    have htop : (⊤ : Submodule ℂ (homPiece N d)) = Submodule.span ℂ (Set.range xb) :=
      span_range_subtype_eq (homPiece N d) xb (span_mono N d)
    -- congruent modulo `I'` to the representative monomial of the same fiber
    have hcong : ∀ b : {b : Fin (N + 1) → ℕ // ∀ i, b i ≤ d i},
        (Submodule.mkQ I') (xb b) = (Submodule.mkQ I') (xmonoK (g0 b)) := by
      intro b
      have h0b : b.1 0 = rep (g0 b) 0 := (congrArg Prod.fst (hrep_fib (g0 b))).symm
      have hclb : clsOf N ρ M (torPart b.1) = clsOf N ρ M (torPart (rep (g0 b))) :=
        (congrArg Prod.snd (hrep_fib (g0 b))).symm
      have hmem_amb : ((xb b : MR N)) - ((xmonoK (g0 b) : homPiece N d) : MR N)
          ∈ subIdeal N ρ true M := by
        rw [hxb, hxmonoK]
        simpa using mono_sub_mem_subIdeal_true d M b.1 (rep (g0 b)) b.2 (hrep_le (g0 b)) h0b hclb
      exact mkQ_eq_of_sub_mem_subIdeal d M (xb b) (xmonoK (g0 b)) hmem_amb
    have hmap : Submodule.map (Submodule.mkQ I') (⊤ : Submodule ℂ (homPiece N d)) ≤
        Submodule.span ℂ (Set.range (fun f : ↥fibSet => (Submodule.mkQ I') (xmonoK f))) := by
      rw [htop, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      rw [hcong b]
      exact Submodule.subset_span (Set.mem_range_self (g0 b))
    have htopQ : Submodule.map (Submodule.mkQ I') (⊤ : Submodule ℂ (homPiece N d)) = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top]
      exact Submodule.mkQ_surjective I'
    rwa [htopQ] at hmap
  -- ### assembly
  have hfin := finrank_quot_eq_card_of_fam I' xmonoK hind hspan
  have hcard0 : Fintype.card ↥fibSet = fibSet.card := Fintype.card_coe fibSet
  have hcard1 : fibSet.card = fibImg N ρ d M := by rw [hfibSet]; rfl
  rw [hfin, hcard0, hcard1]
  exact card_fib_true d M

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.finrank_subIdeal_false_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Definitions and interface lemmas for `Work.BW.finrank_subIdeal_false`

The Hilbert function of the coordinate ring of the closure of `G' = {0} × ker 𝒵` in multidegree
`d` is computed by choosing one representative monomial per class of the torus box
`∏ᵢ [0, d_{i+1}]` modulo the lattice `𝒵 = rowLat M`.  This file sets up that box, the classes,
the chosen representatives, the corresponding monomials `xmono`, and the graded piece
`subPiece` of the vanishing ideal `subIdeal N ρ false M`, together with the small interface
lemmas needed by the two halves of the proof (independence and spanning).
-/

namespace Work.BW

open MvPolynomial

noncomputable section

/-- The torus box multidegree `(d_{i+1})_i`. -/
def mBox {N : ℕ} (d : Fin (N + 1) →₀ ℕ) : Fin N → ℕ := fun i => d i.succ

/-- The set of classes modulo `𝒵 = rowLat M` of the lattice points of the torus box
`∏ᵢ [0, d_{i+1}]`; its cardinality is `boxClassCount N ρ M (fun i => d i.succ)`. -/
noncomputable def clsSet {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ) :
    Finset ((Fin N → ℤ) ⧸ rowLat N ρ M) := by
  classical
  exact (boxPts N (mBox d)).image
    (fun b => (Submodule.Quotient.mk b : (Fin N → ℤ) ⧸ rowLat N ρ M))

/-- A representative lattice point of the box for a realized class. -/
noncomputable def repPt {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) : Fin N → ℤ := by
  classical
  exact Classical.choose (Finset.mem_image.mp c.2)

lemma repPt_mem {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) : repPt d M c ∈ boxPts N (mBox d) := by
  classical
  exact (Classical.choose_spec (Finset.mem_image.mp c.2)).1

lemma repPt_cls {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) :
    (Submodule.Quotient.mk (repPt d M c) : (Fin N → ℤ) ⧸ rowLat N ρ M) = c.1 := by
  classical
  exact (Classical.choose_spec (Finset.mem_image.mp c.2)).2

lemma repPt_mem_Icc {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) :
    repPt d M c ∈ Finset.Icc (0 : Fin N → ℤ) (fun i => ((mBox d) i : ℤ)) := by
  rw [← boxPts_eq_Icc]
  exact repPt_mem d M c

lemma repPt_nonneg {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) (i : Fin N) : 0 ≤ repPt d M c i :=
  (Finset.mem_Icc.mp (repPt_mem_Icc d M c)).1 i

lemma repPt_le {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) (i : Fin N) : repPt d M c i ≤ (d i.succ : ℤ) :=
  (Finset.mem_Icc.mp (repPt_mem_Icc d M c)).2 i

/-- The exponent vector `(0, (repPt)ᵢ)` in the box `{b ∈ degBox N d | b 0 = 0}` attached to a
realized class. -/
noncomputable def repExp {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) : Fin (N + 1) → ℕ :=
  Fin.cons 0 (fun i => (repPt d M c i).toNat)

@[simp] lemma repExp_zero {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) : repExp d M c 0 = 0 := rfl

lemma repExp_succ {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) (i : Fin N) : repExp d M c i.succ = (repPt d M c i).toNat := by
  rw [repExp, Fin.cons_succ]

lemma repExp_le {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) (i : Fin (N + 1)) : repExp d M c i ≤ d i := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    rw [repExp_succ]
    exact Int.toNat_le.mpr (repPt_le d M c j)

lemma torPart_repExp {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) : torPart (repExp d M c) = repPt d M c := by
  funext i
  show ((repExp d M c) i.succ : ℤ) = repPt d M c i
  rw [repExp_succ]
  exact Int.toNat_of_nonneg (repPt_nonneg d M c i)

lemma clsOf_torPart_repExp {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) : clsOf N ρ M (torPart (repExp d M c)) = c.1 := by
  rw [clsOf, torPart_repExp, repPt_cls]

/-- The monomial attached to a realized class, as an element of `homPiece N d`. -/
noncomputable def xmono {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) : homPiece N d :=
  ⟨mono N d (repExp d M c), mono_mem_homPiece N d _ (repExp_le d M c)⟩

@[simp] lemma xmono_coe {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (c : clsSet d M) : ((xmono d M c : homPiece N d) : MR N) = mono N d (repExp d M c) := rfl

/-- The graded piece `(I ⊓ homPiece N d)` of the vanishing ideal of `{0} × ker 𝒵`, as a
submodule of `homPiece N d`. -/
noncomputable def subPiece (N ρ : ℕ) (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ) :
    Submodule ℂ (homPiece N d) :=
  Submodule.comap (homPiece N d).subtype ((subIdeal N ρ false M).restrictScalars ℂ)

/-! ### Interface lemmas for the classification of the graded piece -/

/-- Elements of `subIdeal` vanish at every point of `G'`. -/
lemma subIdeal_vanish_false {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) {y : Fin (N + 1) → ℂ}
    (hy : InSub N ρ false M y) {F : MR N} (hF : F ∈ subIdeal N ρ false M) :
    MvPolynomial.eval (conePt N y) F = 0 := by
  have hle : Ideal.span {G : MR N | (∃ d, G ∈ homPiece N d) ∧
      ∀ z, InSub N ρ false M z → MvPolynomial.eval (conePt N z) G = 0} ≤
      RingHom.ker (MvPolynomial.eval (conePt N y)) := by
    rw [Ideal.span_le]
    rintro G ⟨-, hGy⟩
    exact hGy y hy
  exact hle hF

/-- For a multihomogeneous `F`, membership in `subIdeal N ρ false M` is exactly vanishing on
`G' = {0} × ker 𝒵`. -/
lemma subIdeal_mem_iff_false {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) {d : Fin (N + 1) →₀ ℕ}
    {F : MR N} (hF : F ∈ homPiece N d) :
    F ∈ subIdeal N ρ false M ↔
      ∀ y, InSub N ρ false M y → MvPolynomial.eval (conePt N y) F = 0 :=
  ⟨fun h y hy => subIdeal_vanish_false M hy h, fun h => Ideal.subset_span ⟨⟨d, hF⟩, h⟩⟩

end


/-- `X_{0,1}` vanishes at every point of `G' = {0} × ker 𝒵`, hence lies in the vanishing ideal. -/
lemma X01_mem_subIdeal_false {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) :
    (MvPolynomial.X (((0 : Fin (N + 1)), 1) : Fin (N + 1) × Fin 2) : MR N) ∈
      subIdeal N ρ false M := by
  refine Ideal.subset_span ⟨?_, ?_⟩
  · exact ⟨Finsupp.single (0 : Fin (N + 1)) 1,
      MvPolynomial.isWeightedHomogeneous_X ℂ (mdeg N) _⟩
  · intro y' hy'
    rw [MvPolynomial.eval_X]
    simp [conePt, hy'.1 rfl]

/-- Any multihomogeneous monomial `mono N d b` with `b 0 ≥ 1` vanishes on `G' = {0} × ker 𝒵`,
because `X_{0,1}` does. -/
lemma mono_mem_subIdeal_of_pos {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (b : Fin (N + 1) → ℕ) (hb_le : ∀ i, b i ≤ d i) (hb : 1 ≤ b 0) :
    mono N d b ∈ subIdeal N ρ false M := by
  rw [subIdeal_mem_iff_false M (mono_mem_homPiece N d b hb_le)]
  intro y hy
  rw [eval_conePt_mono, Fin.prod_univ_succ, hy.1 rfl,
    zero_pow (by omega : b 0 ≠ 0), zero_mul]

end Work.BW

end

/- SOURCE: Submission.Work.BW.xmono_linearIndependent -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

noncomputable section

/-- Distinct classes of the torus box have representatives `repPt` whose difference is *not* an
integral combination of the rows of `M`: the class of `repPt d M c` modulo `rowLat N ρ M` is `c`
(`repPt_cls`), so equal classes would force `c = c'`. This is the pairwise distinctness hypothesis
of `char_linearIndependent` for the family `c ↦ repPt d M c`. -/
lemma repPt_class_ne {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    {c c' : clsSet d M} (hne : c ≠ c') :
    ¬ ∃ r : Fin ρ → ℤ, ∀ m, repPt d M c m - repPt d M c' m = ∑ j, r j * M j m := by
  rintro ⟨r, hr⟩
  apply hne
  have hmem : repPt d M c - repPt d M c' ∈ rowLat N ρ M := by
    rw [rowLat, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨r, ?_⟩
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    exact (hr m).symm
  have hq : (Submodule.Quotient.mk (repPt d M c) : (Fin N → ℤ) ⧸ rowLat N ρ M)
      = Submodule.Quotient.mk (repPt d M c') := by
    rw [Submodule.Quotient.eq]
    exact hmem
  rw [repPt_cls d M c, repPt_cls d M c'] at hq
  exact Subtype.ext hq

/-- Evaluating the linear combination `∑ c, g c • xmono d M c` at the cone point over
`Fin.cons 0 y` (`y` the torus coordinates) gives the character combination
`∑ c, g c * ∏ m, y m ^ (repPt d M c m)`. Uses `eval_conePt_mono` and `repExp = Fin.cons 0 ∘ repPt`
(with `repPt` nonnegative, so the `ℕ`-exponents of `repExp` may be read as the integer exponents
of `repPt`). -/
lemma eval_conePt_sum_xmono {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (g : clsSet d M → ℂ) (y : Fin N → ℂ) :
    MvPolynomial.eval (conePt N (Fin.cons 0 y))
      (((∑ c, g c • xmono d M c : homPiece N d)) : MR N)
      = ∑ c, g c * ∏ m, y m ^ (repPt d M c m) := by
  have hcoe : (((∑ c, g c • xmono d M c : homPiece N d)) : MR N)
      = ∑ c, g c • ((xmono d M c : homPiece N d) : MR N) := by
    change (homPiece N d).subtype (∑ c, g c • xmono d M c) = _
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [map_smul]
    rfl
  rw [hcoe, map_sum]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [xmono_coe, MvPolynomial.smul_eval, eval_conePt_mono]
  congr 1
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, repExp_zero, repExp_succ, pow_zero, one_mul]
  refine Finset.prod_congr rfl ?_
  intro m _
  rw [← zpow_natCast (y m) ((repPt d M c m).toNat),
    Int.toNat_of_nonneg (repPt_nonneg d M c m)]

/-- The monomials `xmono d M c` (one per class `c` of the torus box `∏ᵢ [0, d_{i+1}]` modulo the row lattice `𝒵 = rowLat M`) are linearly independent modulo the graded piece `subPiece N ρ d M` of the vanishing ideal of `G' = {0} × ker 𝒵`: any `ℂ`-linear combination `∑ c, g c • xmono d M c` lying in `subPiece` has all coefficients `g c = 0`. Evaluate at `conePt N y` for `y ∈ InSub N ρ false M` (`subIdeal_vanish_false`, `eval_conePt_mono`), specialise to `y = Fin.cons 0 y'`, and apply `char_linearIndependent` using `clsOf_torPart_repExp`. -/
theorem xmono_linearIndependent {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (hM : PrimSys M) (g : clsSet d M → ℂ)
    (hg : (∑ c, g c • xmono d M c) ∈ subPiece N ρ d M) :
    ∀ c, g c = 0 := by
  refine char_linearIndependent_fintype M hM (fun c => repPt d M c) ?_ g ?_
  · intro c c' hne
    exact repPt_class_ne d M hne
  · intro y hy hyk
    have hIn : InSub N ρ false M (Fin.cons 0 y) := by
      refine ⟨?_, ?_, ?_⟩
      · intro _
        rfl
      · intro i
        simpa only [Fin.cons_succ] using hy i
      · intro j
        simpa only [Fin.cons_succ] using hyk j
    have hvanish : MvPolynomial.eval (conePt N (Fin.cons 0 y))
        (((∑ c, g c • xmono d M c : homPiece N d)) : MR N) = 0 :=
      subIdeal_vanish_false M hIn hg
    rw [← eval_conePt_sum_xmono d M g y]
    exact hvanish

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.xmono_span -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

/-- The classes of the monomials `xmono d M c` (one per class `c` of the torus box `∏ᵢ [0, d_{i+1}]` modulo `𝒵 = rowLat M`) span the quotient `homPiece N d ⧸ subPiece N ρ d M`. Use `span_mono` for `homPiece N d`, push through the surjective `Submodule.mkQ (subPiece N ρ d M)`, and for each monomial `mono N d b` with `bᵢ ≤ dᵢ`: if `b 0 = 0` it is congruent mod `subPiece` to `xmono d M c` for the class `c` of `torPart b` (`eval_mono_eq_of_rowLat`, `subIdeal_mem_iff_false`); if `b 0 ≥ 1` it lies in `subPiece` (`mono_mem_subIdeal_of_pos`). -/
theorem xmono_span {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ) :
    ⊤ ≤ Submodule.span ℂ (Set.range (fun c : clsSet d M =>
      (Submodule.mkQ (subPiece N ρ d M)) (xmono d M c))) := by
  classical
  -- It suffices to hit every element of the quotient, using surjectivity of `mkQ`.
  rw [top_le_iff, Submodule.eq_top_iff']
  intro x
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective (subPiece N ρ d M) x
  -- The target submodule of the quotient.
  set T : Submodule ℂ (homPiece N d ⧸ subPiece N ρ d M) :=
    Submodule.span ℂ (Set.range (fun c : clsSet d M =>
      (Submodule.mkQ (subPiece N ρ d M)) (xmono d M c))) with hTdef
  -- The monomials `mono N d b` (`b i ≤ d i`), viewed inside `homPiece N d`, span it.
  have hspanTop : Submodule.span ℂ (Set.range (fun b : {b : Fin (N + 1) → ℕ // ∀ i, b i ≤ d i} =>
      (⟨mono N d b.1, mono_mem_homPiece N d b.1 b.2⟩ : homPiece N d))) = ⊤ := by
    have hset : (⇑(homPiece N d).subtype '' Set.range (fun b : {b : Fin (N + 1) → ℕ // ∀ i, b i ≤ d i} =>
        (⟨mono N d b.1, mono_mem_homPiece N d b.1 b.2⟩ : homPiece N d)))
        = Set.range (fun b : {b : Fin (N + 1) → ℕ // ∀ i, b i ≤ d i} => mono N d b.1) := by
      ext y
      constructor
      · rintro ⟨z, ⟨b, rfl⟩, rfl⟩
        exact ⟨b, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨_, ⟨b, rfl⟩, rfl⟩
    have hmap : Submodule.map (homPiece N d).subtype
        (Submodule.span ℂ (Set.range (fun b : {b : Fin (N + 1) → ℕ // ∀ i, b i ≤ d i} =>
          (⟨mono N d b.1, mono_mem_homPiece N d b.1 b.2⟩ : homPiece N d)))) = homPiece N d := by
      rw [Submodule.map_span, hset, ← span_mono N d]
    have hinj : Function.Injective (Submodule.map (homPiece N d).subtype) :=
      Submodule.map_injective_of_injective (Submodule.subtype_injective _)
    rw [← hinj.eq_iff]
    rw [hmap, Submodule.map_subtype_top]
  -- Classification of a single monomial according to its `X_{0,1}`-exponent `b 0`.
  have hkey : ∀ (b : Fin (N + 1) → ℕ) (hb : ∀ i, b i ≤ d i),
      (Submodule.mkQ (subPiece N ρ d M))
        (⟨mono N d b, mono_mem_homPiece N d b hb⟩ : homPiece N d) ∈ T := by
    intro b hb
    by_cases hb0 : b 0 = 0
    · -- `b 0 = 0`: the monomial is congruent mod `subIdeal` to the chosen `xmono` of its class.
      have hmem : torPart b ∈ boxPts N (mBox d) := by
        rw [boxPts_eq_Icc, Finset.mem_Icc]
        constructor
        · intro i; exact Int.natCast_nonneg _
        · intro i
          have h := hb i.succ
          have h' : (b i.succ : ℤ) ≤ (d i.succ : ℤ) := by exact_mod_cast h
          simpa [torPart, mBox] using h'
      let c : clsSet d M := ⟨clsOf N ρ M (torPart b), Finset.mem_image.mpr ⟨torPart b, hmem, rfl⟩⟩
      have hc : (c : (Fin N → ℤ) ⧸ rowLat N ρ M) = clsOf N ρ M (torPart b) := rfl
      -- The chosen representative `repPt d M c` of the class of `torPart b` differs from `torPart b`
      -- by an element of the row lattice.
      have hrep : (Submodule.Quotient.mk (p := rowLat N ρ M) (repPt d M c))
          = (Submodule.Quotient.mk (p := rowLat N ρ M) (torPart b)) := by
        rw [repPt_cls, hc, clsOf]
      have hdiff : repPt d M c - torPart b ∈ rowLat N ρ M :=
        (Submodule.Quotient.eq (rowLat N ρ M)).mp hrep
      have hd0 : repExp d M c 0 = b 0 := by rw [repExp_zero]; omega
      have hcl : ((fun i : Fin N => (repExp d M c i.succ : ℤ)) - (fun i : Fin N => (b i.succ : ℤ)))
          ∈ rowLat N ρ M := by
        show torPart (repExp d M c) - torPart b ∈ rowLat N ρ M
        rw [torPart_repExp]
        exact hdiff
      -- Hence the two monomials agree on `G'`, so their difference lies in the vanishing ideal.
      have hmemI : mono N d (repExp d M c) - mono N d b ∈ subIdeal N ρ false M := by
        rw [subIdeal_mem_iff_false M (Submodule.sub_mem _
          (mono_mem_homPiece N d _ (repExp_le d M c)) (mono_mem_homPiece N d b hb))]
        intro y hy
        rw [map_sub, eval_mono_eq_of_rowLat M d (repExp d M c) b hd0 hcl y hy.2.1 hy.2.2, sub_self]
      have hsub : (⟨mono N d b, mono_mem_homPiece N d b hb⟩ : homPiece N d) - (xmono d M c)
          ∈ subPiece N ρ d M := by
        show ((mono N d b : MR N) - mono N d (repExp d M c)) ∈ subIdeal N ρ false M
        have h2 := neg_mem hmemI
        rwa [neg_sub] at h2
      have hmk : (Submodule.mkQ (subPiece N ρ d M))
            (⟨mono N d b, mono_mem_homPiece N d b hb⟩ : homPiece N d)
          = (Submodule.mkQ (subPiece N ρ d M)) (xmono d M c) := by
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hsub
      rw [hmk]
      exact Submodule.subset_span ⟨c, rfl⟩
    · -- `b 0 ≥ 1`: the monomial vanishes on `G'`, so it maps to zero in the quotient.
      have hbpos : 1 ≤ b 0 := by omega
      have hmemb : mono N d b ∈ subIdeal N ρ false M := mono_mem_subIdeal_of_pos d M b hb hbpos
      have hsub : (⟨mono N d b, mono_mem_homPiece N d b hb⟩ : homPiece N d) ∈ subPiece N ρ d M := hmemb
      have hz : (Submodule.mkQ (subPiece N ρ d M))
          (⟨mono N d b, mono_mem_homPiece N d b hb⟩ : homPiece N d) = 0 := by
        rw [Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hsub
      rw [hz]
      exact T.zero_mem
  have hle : Submodule.span ℂ (Set.range (fun b : {b : Fin (N + 1) → ℕ // ∀ i, b i ≤ d i} =>
      (⟨mono N d b.1, mono_mem_homPiece N d b.1 b.2⟩ : homPiece N d))) ≤
      Submodule.comap (Submodule.mkQ (subPiece N ρ d M)) T := by
    rw [Submodule.span_le]
    rintro y ⟨b, rfl⟩
    exact hkey b.1 b.2
  exact hle (by rw [hspanTop]; trivial)

end Work.BW

end

/- SOURCE: Submission.Work.BW.finrank_subIdeal_false -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open MvPolynomial

noncomputable section

/-! ### General linear-algebra assembly -/

/-- If a finite family `x` of vectors of `V` is linearly independent modulo `I'` (`hind`) and its
image spans `V ⧸ I'` (`hspan`), then `V ⧸ I'` has dimension `Fintype.card ι`. -/
theorem finrank_quot_eq_card_of {V : Type*} [AddCommGroup V] [Module ℂ V]
    (I' : Submodule ℂ V) {ι : Type*} [Fintype ι] (x : ι → V)
    (hind : ∀ g : ι → ℂ, (∑ i, g i • x i) ∈ I' → ∀ i, g i = 0)
    (hspan : ⊤ ≤ Submodule.span ℂ
      (Set.range (fun i => (Submodule.mkQ I') (x i)))) :
    Module.finrank ℂ (V ⧸ I') = Fintype.card ι := by
  have hi : LinearIndependent ℂ (fun i => (Submodule.mkQ I') (x i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (Submodule.mkQ I') (∑ i, g i • x i)
        = ∑ i, g i • (Submodule.mkQ I') (x i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_smul])
    have hker : (Submodule.mkQ I') (∑ i, g i • x i) = 0 := by rw [hsum, hg]
    have hg' : (∑ i, g i • x i) ∈ I' := by
      rw [← Submodule.ker_mkQ I']
      exact LinearMap.mem_ker.mpr hker
    exact hind g hg'
  exact Module.finrank_eq_card_basis (Module.Basis.mk hi hspan)

/-- The Hilbert function of the coordinate ring of the closure of `G' = {0} × ker 𝒵` in multidegree `d`: the graded piece `(R/I)_d` has dimension exactly `#(classes of the box ∏ᵢ[0,d_{i+1}] mod 𝒵)`.

Here `I = subIdeal N ρ false M` is the multihomogeneous vanishing ideal of `G' = {0} × ker 𝒵` (`𝒵` = row lattice of `M`, `PrimSys M`), and the graded piece is `homPiece N d ⧸ (I ⊓ homPiece N d)`, i.e. `Submodule.comap (homPiece N d).subtype (I.restrictScalars ℂ)`.

Route (hints, all ingredients available elsewhere in the workspace): membership of a multihomogeneous `F` in `subIdeal` is exactly vanishing at the cone points of `InSub`; the monomials `mono N d b`, `bᵢ ≤ dᵢ`, span `homPiece N d` (`Submission.Work.BW.span_mono`); `X_{0,1} ∈ I` when `ε = false`, so every `mono N d b` with `b 0 ≥ 1` lies in `I`; monomials with equal `b 0` and torus parts congruent mod `rowLat` agree on `ker 𝒵` (`Submission.Work.BW.eval_mono_eq_of_rowLat`); distinct classes give linearly independent characters (`Submission.Work.BW.char_linearIndependent`). The class of a point `(bᵢ)_{i≥1}` is `clsOf N ρ M (torPart b)`, and the number of classes realized is `boxClassCount N ρ M (fun i => d i.succ)` (`Submission.Work.BW.card_fib_false`).

Concretely: choose one representative exponent vector `rep c ∈ {b ∈ degBox N d | b 0 = 0}` for each realized class `c`; these span `homPiece N d` modulo `I ⊓ homPiece N d` and are linearly independent there, so the dimension equals the number of realized classes. -/
theorem finrank_subIdeal_false {N ρ : ℕ} (d : Fin (N + 1) →₀ ℕ) (M : Fin ρ → Fin N → ℤ)
    (hM : PrimSys M) :
    Module.finrank ℂ (homPiece N d ⧸ Submodule.comap (homPiece N d).subtype
        ((subIdeal N ρ false M).restrictScalars ℂ))
      = boxClassCount N ρ M (fun i => d i.succ) := by
  have hmain : Module.finrank ℂ (homPiece N d ⧸ Submodule.comap (homPiece N d).subtype
        ((subIdeal N ρ false M).restrictScalars ℂ)) = Fintype.card (clsSet d M) :=
    finrank_quot_eq_card_of (subPiece N ρ d M) (xmono d M)
      (xmono_linearIndependent d M hM) (xmono_span d M)
  rw [hmain, Fintype.card_coe]
  rfl

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.mat_vecMul_eq_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If an integer square matrix `A` has nonzero determinant, then any integer vector `c` with
`∑ j, c j * A j b = 0` for every column index `b` must vanish. -/
theorem mat_vecMul_eq_zero {ρ : ℕ} (A : Matrix (Fin ρ) (Fin ρ) ℤ) (hA : A.det ≠ 0)
    (c : Fin ρ → ℤ) (hc : ∀ b, ∑ j, c j * A j b = 0) : c = 0 := by
  -- The hypothesis says that the row vector `c` annihilates every column of `A`;
  -- equivalently `Aᵀ *ᵥ c = 0`.
  have hB : Matrix.mulVec (Matrix.transpose A) c = 0 := by
    funext b
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hc b
  -- Multiply both sides on the left by the adjugate matrix: `adj(Aᵀ) * Aᵀ = det(Aᵀ) • 1`.
  have h1 : Matrix.mulVec (Matrix.adjugate (Matrix.transpose A) * Matrix.transpose A) c = 0 := by
    rw [← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero]
  have h2 : A.det • c = 0 := by
    have hh := h1
    rw [Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
    exact hh
  -- Hence `det A • c = 0`, and since `ℤ` is a domain with `det A ≠ 0`, `c = 0`.
  funext b
  have hb : A.det * c b = 0 := by
    have := congr_fun h2 b
    simpa using this
  exact (mul_eq_zero.mp hb).resolve_left hA

end Work.BW

end

/- SOURCE: Submission.Work.BW.natAbs_det_smul_mem_span -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For an integer square matrix `A`, the multiple `|det A| • y` of any integer vector `y` lies in
the `ℤ`-span of the rows of `A`. (Cramer / adjugate: `adj A * A = det A • 1` exhibits `det A • eᵢ`
in the row span.) -/
theorem natAbs_det_smul_mem_span {ρ : ℕ} (A : Matrix (Fin ρ) (Fin ρ) ℤ) (y : Fin ρ → ℤ) :
    ((A.det.natAbs : ℤ) • y) ∈ Submodule.span ℤ (Set.range (fun j => A j)) := by
  set S := Submodule.span ℤ (Set.range (fun j => A j)) with hS
  -- Every row of `A` lies in `S`.
  have hA : ∀ j, A j ∈ S := fun j => Submodule.subset_span (Set.mem_range_self j)
  -- Cramer's rule applied to `Aᵀ` writes `det A • y` as a `ℤ`-combination of the rows of `A`.
  have hd : A.det • y ∈ S := by
    have h := Matrix.mulVec_cramer A.transpose y
    rw [Matrix.det_transpose] at h
    rw [Matrix.mulVec_transpose] at h
    rw [Matrix.vecMul_eq_sum] at h
    rw [← h]
    exact Submodule.sum_mem S (fun j _ => Submodule.smul_mem S _ (hA j))
  -- Replace `det A` by `|det A|`; the two differ by a sign.
  rcases Int.natAbs_eq A.det with h | h
  · rw [h.symm]; exact hd
  · have hh : (↑(A.det.natAbs) : ℤ) = -A.det := by omega
    rw [hh, neg_smul]
    exact S.neg_mem hd

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_rep_mod -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If `d > 0` and the subgroup `L ⊆ ℤ^ρ` contains `d • ℤ^ρ`, then every coset of `L` has a
representative all of whose coordinates lie in `[0, d)`: take any lift and reduce each coordinate
modulo `d` (`L ∋ d • k = lift - reduction`). -/
theorem exists_rep_mod {ρ : ℕ} (L : Submodule ℤ (Fin ρ → ℤ)) (d : ℕ) (hd : 0 < d)
    (hmem : ∀ y : Fin ρ → ℤ, ((d : ℤ) • y) ∈ L) :
    ∃ rep : (Fin ρ → ℤ) ⧸ L → (Fin ρ → ℤ),
      (∀ c, Submodule.Quotient.mk (rep c) = c) ∧
        ∀ c i, 0 ≤ rep c i ∧ rep c i < (d : ℤ) := by
  -- Reduce every coordinate of the canonical lift `Quotient.out c` modulo `d`.
  refine ⟨fun c i => Quotient.out c i % (d : ℤ), ?_, ?_⟩
  · intro c
    -- It suffices that the difference `lift - reduction` lies in `L`.
    have hmem' : Quotient.out c - (fun i => Quotient.out c i % (d : ℤ)) ∈ L := by
      have hcoord : Quotient.out c - (fun i => Quotient.out c i % (d : ℤ)) =
          (d : ℤ) • (fun i => Quotient.out c i / (d : ℤ)) := by
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have h := Int.mul_ediv_add_emod (Quotient.out c i) (d : ℤ)
        linarith
      rw [hcoord]
      exact hmem _
    have h2 : Submodule.Quotient.mk (Quotient.out c) =
        Submodule.Quotient.mk (fun i => Quotient.out c i % (d : ℤ)) :=
      (Submodule.Quotient.eq L).mpr hmem'
    rw [Submodule.Quotient.mk_out c] at h2
    exact h2.symm
  · intro c i
    exact ⟨Int.emod_nonneg _ (by exact_mod_cast hd.ne'),
      Int.emod_lt_of_pos _ (by exact_mod_cast hd)⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.boxClass_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped BigOperators

namespace Work.BW
-- ==== definitions for the argument ====

noncomputable def projJ {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) :
    (Fin N → ℤ) →ₗ[ℤ] (Fin ρ → ℤ) :=
  LinearMap.pi (fun b : Fin ρ =>
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin N => ℤ) (J.orderEmbOfFin hJ b))

lemma projJ_apply {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ)
    (x : Fin N → ℤ) (b : Fin ρ) : projJ J hJ x b = x (J.orderEmbOfFin hJ b) := by
  simp [projJ]

noncomputable def jIdx {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) (i : Fin N)
    (h : i ∈ J) : Fin ρ :=
  (J.orderIsoOfFin hJ).symm ⟨i, h⟩

lemma orderEmbOfFin_jIdx {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) (i : Fin N)
    (h : i ∈ J) : J.orderEmbOfFin hJ (jIdx J hJ i h) = i := by
  unfold jIdx
  have h1 := Finset.coe_orderIsoOfFin_apply J hJ ((J.orderIsoOfFin hJ).symm ⟨i, h⟩)
  rw [OrderIso.apply_symm_apply] at h1
  simpa using h1.symm

noncomputable def pt {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) (r : Fin ρ → ℤ)
    (b : Fin N → ℤ) : Fin N → ℤ :=
  fun i => if h : i ∈ J then r (jIdx J hJ i h) else b i

lemma pt_projJ {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) (r : Fin ρ → ℤ)
    (b : Fin N → ℤ) : projJ J hJ (pt J hJ r b) = r := by
  funext b'
  rw [projJ_apply]
  simp only [pt]
  rw [dif_pos (J.orderEmbOfFin_mem hJ b')]
  congr 1
  exact (J.orderEmbOfFin hJ).injective (by rw [orderEmbOfFin_jIdx])

lemma pt_of_notMem {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) (r : Fin ρ → ℤ)
    (b : Fin N → ℤ) {i : Fin N} (hi : i ∉ J) : pt J hJ r b i = b i := by
  simp only [pt]
  rw [dif_neg hi]

end Work.BW

namespace Work.BW

/-- The quotient of `ℤ^ρ` by the `ℤ`-span of the rows of a *non-singular* integer matrix `A` has
exactly `|det A|` elements.  (Smith normal form / covolume: the rows form a `ℤ`-basis of their
span, and the determinant of that basis against the standard basis is `det A`.) -/
lemma nat_card_span_rows_ne {ρ : ℕ} (A : Matrix (Fin ρ) (Fin ρ) ℤ) (hA : A.det ≠ 0) :
    Nat.card ((Fin ρ → ℤ) ⧸ Submodule.span ℤ (Set.range (fun j => A j))) = A.det.natAbs := by
  classical
  have hli : LinearIndependent ℤ (fun j : Fin ρ => A j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hceq : c = 0 := mat_vecMul_eq_zero A hA c (fun b => by
      have h := congrFun hc b
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h)
    exact congrFun hceq i
  let N : Submodule ℤ (Fin ρ → ℤ) := Submodule.span ℤ (Set.range (fun j => A j))
  let bN : Module.Basis (Fin ρ) ℤ ↥N := Module.Basis.span hli
  let b : Module.Basis (Fin ρ) ℤ (Fin ρ → ℤ) := Pi.basisFun ℤ (Fin ρ)
  have key : (b.det (Subtype.val ∘ ⇑bN)).natAbs = Nat.card ((Fin ρ → ℤ) ⧸ N) :=
    Submodule.natAbs_det_basis_change b N bN
  rw [← key]
  congr 1
  rw [Module.Basis.det_apply, ← Matrix.det_transpose A]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
    Function.comp_apply, b, bN]
  exact congrFun (congrArg Subtype.val (Module.Basis.span_apply hli j)) i

/-- Lower bound for the number of classes of a box modulo a lattice: for an integer matrix `M : Fin ρ → Fin N → ℤ`, a box `∏ᵢ [0, mᵢ]` whose `J`-coordinates are large enough that the `J`-sub-box contains `{0,…,|Δ_J|-1}^J` (`|Δ_J| ≤ mⱼ + 1` for `j ∈ J`), and every `ρ`-set `J` of columns, `|Δ_J| · ∏_{i∉J}(mᵢ+1)` is at most the number of classes of the box modulo the lattice spanned by the rows of `M`. (For each of the `|Δ_J|` classes of `ℤ^J/L_J` pick a representative in the `J`-sub-box and translate the `Jᶜ`-sub-box: the translates are pairwise inequivalent, since `(u_J = 0 ∧ (0,u) ∈ L) ⟹ u = 0` when `det M|_J ≠ 0`.) -/
theorem boxClass_lower {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (m : Fin N → ℕ)
    (J : Finset (Fin N)) (hJ : J.card = ρ)
    (hbig : ∀ j ∈ J, (minorJ M J hJ).natAbs ≤ m j + 1) :
    |(minorJ M J hJ : ℚ)| * ∏ i ∈ Jᶜ, ((m i : ℚ) + 1) ≤ (boxClassCount N ρ M m : ℚ) := by
  classical
  set A : Matrix (Fin ρ) (Fin ρ) ℤ := fun a b => M a (J.orderEmbOfFin hJ b) with hAdef
  have hdetA : A.det = minorJ M J hJ := rfl
  set d : ℕ := A.det.natAbs with hddef
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hdet0 : A.det = 0 := by rw [hddef] at hd0; exact Int.natAbs_eq_zero.mp hd0
    have hminj : minorJ M J hJ = 0 := by rw [← hdetA, hdet0]
    rw [hminj]
    simp only [Int.cast_zero, abs_zero, zero_mul]
    exact Nat.cast_nonneg _
  · have hdet_ne : A.det ≠ 0 := by
      intro h0; rw [hddef, h0, Int.natAbs_zero] at hdpos; exact absurd hdpos (lt_irrefl 0)
    set L : Submodule ℤ (Fin ρ → ℤ) := Submodule.span ℤ (Set.range (fun j => A j)) with hLdef
    have hLcard : Nat.card ((Fin ρ → ℤ) ⧸ L) = d := by
      rw [hLdef, hddef]; exact nat_card_span_rows_ne A hdet_ne
    have hLmem : ∀ y : Fin ρ → ℤ, ((d : ℤ) • y) ∈ L := by
      intro y; rw [hLdef, hddef]; exact natAbs_det_smul_mem_span A y
    obtain ⟨rep, hrep_mk, hrep_lt⟩ := exists_rep_mod L d hdpos hLmem
    haveI : Finite ((Fin ρ → ℤ) ⧸ L) :=
      (Nat.card_ne_zero.mp (by rw [hLcard]; exact hdpos.ne')).2
    letI : Fintype ((Fin ρ → ℤ) ⧸ L) := Fintype.ofFinite _
    set Reps : Finset (Fin ρ → ℤ) := (Finset.univ : Finset ((Fin ρ → ℤ) ⧸ L)).image rep
      with hRepsdef
    have hReps_card : Reps.card = d := by
      have hinj : Set.InjOn rep ↑(Finset.univ : Finset ((Fin ρ → ℤ) ⧸ L)) := by
        intro c _ c' _ hcc
        have h1 := congrArg (fun z : Fin ρ → ℤ => (Submodule.Quotient.mk z : (Fin ρ → ℤ) ⧸ L)) hcc
        rw [hrep_mk, hrep_mk] at h1
        exact h1
      rw [hRepsdef, Finset.card_image_of_injOn hinj, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hLcard]
    set boxJC : Finset (Fin N → ℤ) :=
      Fintype.piFinset (fun i : Fin N => (if i ∈ J then ({0} : Finset ℤ) else Finset.Icc 0 (m i)))
      with hboxJCdef
    have hboxJC_mem : ∀ b : Fin N → ℤ, b ∈ boxJC ↔
        (∀ i ∈ J, b i = 0) ∧ (∀ i ∉ J, 0 ≤ b i ∧ b i ≤ (m i : ℤ)) := by
      intro b
      rw [hboxJCdef, Fintype.mem_piFinset]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have hh := h i; rw [if_pos hi, Finset.mem_singleton] at hh; exact hh
        · have hh := h i; rw [if_neg hi, Finset.mem_Icc] at hh; exact hh
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i ∈ J
        · rw [if_pos hi, Finset.mem_singleton]; exact h1 i hi
        · rw [if_neg hi, Finset.mem_Icc]; exact h2 i hi
    have hboxJC_card : boxJC.card = ∏ i ∈ Jᶜ, (m i + 1) := by
      rw [hboxJCdef, Fintype.card_piFinset]
      have h1 : ∀ i : Fin N,
          ((if i ∈ J then ({0} : Finset ℤ) else Finset.Icc 0 (m i))).card =
            (if i ∈ J then 1 else (m i + 1)) := by
        intro i
        by_cases hi : i ∈ J
        · simp only [hi, if_true, Finset.card_singleton]
        · simp only [hi, if_false, Int.card_Icc]
          have h2 : (m i : ℤ) + 1 - 0 = ((m i + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [h2, Int.toNat_natCast]
      trans ∏ i : Fin N, (if i ∈ J then 1 else (m i + 1))
      · exact Finset.prod_congr rfl (fun i _ => h1 i)
      · rw [Finset.prod_ite]
        simp only [Finset.prod_const_one, one_mul]
        congr 1
        ext x
        simp
    have hd_le : ∀ j ∈ J, (d : ℤ) ≤ (m j : ℤ) + 1 := by
      intro j hj
      have h1 : d ≤ m j + 1 := by rw [hddef, hdetA]; exact hbig j hj
      exact_mod_cast h1
    have hboxPts_mem : ∀ x : Fin N → ℤ, x ∈ boxPts N m ↔ ∀ i, 0 ≤ x i ∧ x i ≤ (m i : ℤ) := by
      intro x
      rw [boxPts_eq_Icc N m, Finset.mem_Icc, Pi.le_def]
      constructor
      · rintro ⟨h1, h2⟩ i; exact ⟨by simpa using h1 i, by simpa using h2 i⟩
      · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    have hmap : Submodule.map (projJ J hJ) (rowLat N ρ M) = L := by
      have hfun : (⇑(projJ J hJ) ∘ M) = (fun j : Fin ρ => A j) := by
        funext j b
        simp only [Function.comp_apply, hAdef, projJ_apply]
      rw [rowLat, hLdef, Submodule.map_span, ← Set.range_comp, hfun]
    have hker : ∀ z ∈ rowLat N ρ M, projJ J hJ z = 0 → z = 0 := by
      intro z hz hz0
      rw [rowLat, Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨c, hc⟩ := hz
      have h1 : projJ J hJ (∑ j, c j • M j) = 0 := by rw [hc]; exact hz0
      rw [map_sum] at h1
      have h2 : ∀ b, ∑ j, c j * A j b = 0 := by
        intro b
        have h3 := congrFun h1 b
        simpa [hAdef, projJ_apply, Finset.sum_apply] using h3
      have hc0 : c = 0 := mat_vecMul_eq_zero A hdet_ne c h2
      rw [← hc, hc0]
      simp
    have hMapsTo : Set.MapsTo
        (fun p : (Fin ρ → ℤ) × (Fin N → ℤ) =>
          (Submodule.Quotient.mk (pt J hJ p.1 p.2) : (Fin N → ℤ) ⧸ rowLat N ρ M))
        ↑(Reps ×ˢ boxJC)
        ↑((boxPts N m).image (fun b => (Submodule.Quotient.mk b : (Fin N → ℤ) ⧸ rowLat N ρ M))) := by
      rintro ⟨r, b⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product] at hp
      obtain ⟨hr, hb⟩ := hp
      simp only [Finset.mem_coe, Finset.mem_image]
      refine ⟨pt J hJ r b, ?_, rfl⟩
      rw [hboxPts_mem]
      intro i
      constructor
      · by_cases hi : i ∈ J
        · rw [pt, dif_pos hi]
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hr
          exact (hrep_lt c _).1
        · rw [pt, dif_neg hi]
          exact ((hboxJC_mem b).mp hb).2 i hi |>.1
      · by_cases hi : i ∈ J
        · rw [pt, dif_pos hi]
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hr
          have h1 := (hrep_lt c (jIdx J hJ i hi)).2
          have h2 := hd_le i hi
          linarith
        · rw [pt, dif_neg hi]
          exact ((hboxJC_mem b).mp hb).2 i hi |>.2
    have hInj : Set.InjOn
        (fun p : (Fin ρ → ℤ) × (Fin N → ℤ) =>
          (Submodule.Quotient.mk (pt J hJ p.1 p.2) : (Fin N → ℤ) ⧸ rowLat N ρ M))
        ↑(Reps ×ˢ boxJC) := by
      rintro ⟨r, b⟩ hp ⟨r', b'⟩ hp' heq
      simp only [Finset.mem_coe, Finset.mem_product] at hp hp'
      obtain ⟨hr, hb⟩ := hp
      obtain ⟨hr', hb'⟩ := hp'
      obtain ⟨c, -, hcr⟩ := Finset.mem_image.mp hr
      obtain ⟨c', -, hc'r'⟩ := Finset.mem_image.mp hr'
      have hsub : pt J hJ r b - pt J hJ r' b' ∈ rowLat N ρ M :=
        (Submodule.Quotient.eq (rowLat N ρ M)).mp heq
      have hproj : projJ J hJ (pt J hJ r b - pt J hJ r' b') ∈ L := by
        rw [← hmap]
        exact Submodule.mem_map.mpr ⟨_, hsub, rfl⟩
      rw [map_sub, pt_projJ, pt_projJ] at hproj
      have hmk : (Submodule.Quotient.mk r : (Fin ρ → ℤ) ⧸ L) = Submodule.Quotient.mk r' :=
        (Submodule.Quotient.eq L).mpr hproj
      rw [← hcr, ← hc'r', hrep_mk, hrep_mk] at hmk
      have hrr' : r = r' := by rw [← hcr, ← hc'r', hmk]
      have hsub2 : pt J hJ r b - pt J hJ r b' ∈ rowLat N ρ M := by simpa [hrr'] using hsub
      have hker0 : projJ J hJ (pt J hJ r b - pt J hJ r b') = 0 := by
        rw [map_sub, pt_projJ, pt_projJ, sub_self]
      have hzero : pt J hJ r b - pt J hJ r b' = 0 := hker _ hsub2 hker0
      have hbb' : b = b' := by
        funext i
        by_cases hi : i ∈ J
        · rw [((hboxJC_mem b).mp hb).1 i hi, ((hboxJC_mem b').mp hb').1 i hi]
        · have hi' := congrFun hzero i
          rw [Pi.sub_apply, pt_of_notMem J hJ r b hi, pt_of_notMem J hJ r b' hi] at hi'
          exact sub_eq_zero.mp hi'
      rw [hrr', hbb']
    have hle := Finset.card_le_card_of_injOn
      (fun p : (Fin ρ → ℤ) × (Fin N → ℤ) =>
        (Submodule.Quotient.mk (pt J hJ p.1 p.2) : (Fin N → ℤ) ⧸ rowLat N ρ M))
      hMapsTo hInj
    rw [Finset.card_product, hReps_card, hboxJC_card] at hle
    have hcast : ((d * ∏ i ∈ Jᶜ, (m i + 1) : ℕ) : ℚ) ≤ (boxClassCount N ρ M m : ℚ) := by
      exact_mod_cast hle
    rw [Nat.cast_mul, Nat.cast_prod] at hcast
    push_cast at hcast
    have hdc : (d : ℚ) = |(minorJ M J hJ : ℚ)| := by
      rw [hddef, ← hdetA]
      calc ((A.det.natAbs : ℕ) : ℚ) = (((A.det.natAbs : ℕ) : ℤ) : ℚ) := by simp
        _ = ((|A.det| : ℤ) : ℚ) := by rw [Int.natCast_natAbs]
        _ = |(A.det : ℚ)| := Int.cast_abs
    rw [← hdc]
    exact hcast

end Work.BW

end

/- SOURCE: Submission.Work.BW.boxClassCount_le_image -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If a `ℤ`-linear map `Ψ : ℤ^N → ℤ^{N-ρ}` has kernel exactly the row lattice `rowLat N ρ M`, then the number of classes of the box `∏ᵢ [0, mᵢ]` modulo `rowLat M` is at most the number of distinct values that `Ψ` takes on the box. (Two box points with the same value of `Ψ` differ by an element of the kernel, hence lie in the same class, so the quotient map is a function of `Ψ`.) -/
theorem boxClassCount_le_image {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ)
    (Ψ : (Fin N → ℤ) →ₗ[ℤ] (Fin (N - ρ) → ℤ))
    (hker : LinearMap.ker Ψ = rowLat N ρ M) (m : Fin N → ℕ) :
    boxClassCount N ρ M m ≤ ((boxPts N m).image Ψ).card := by
  classical
  -- The quotient projection `q : ℤ^N → ℤ^N/𝒵`.
  set q : (Fin N → ℤ) → (Fin N → ℤ) ⧸ rowLat N ρ M :=
    fun v => Submodule.Quotient.mk v with hq
  -- Two points have the same image under `Ψ` exactly when they are equal modulo `𝒵`,
  -- because `ker Ψ = 𝒵`.
  have key : ∀ v w : Fin N → ℤ, q v = q w ↔ Ψ v = Ψ w := by
    intro v w
    show (Submodule.Quotient.mk v : (Fin N → ℤ) ⧸ rowLat N ρ M) = Submodule.Quotient.mk w ↔
      Ψ v = Ψ w
    rw [Submodule.Quotient.eq, ← hker, LinearMap.mem_ker]
    simp [map_sub, sub_eq_zero]
  -- Hence the class of a box point is a function of the value of `Ψ` on it: any preimage
  -- of that value under `Ψ` has the same class.
  let f : (Fin (N - ρ) → ℤ) → (Fin N → ℤ) ⧸ rowLat N ρ M :=
    fun y => if h : ∃ v, Ψ v = y then (Submodule.Quotient.mk (Classical.choose h) :
      (Fin N → ℤ) ⧸ rowLat N ρ M) else 0
  have hf : ∀ b ∈ boxPts N m, f (Ψ b) =
      (Submodule.Quotient.mk b : (Fin N → ℤ) ⧸ rowLat N ρ M) := by
    intro b _
    have hex : ∃ v, Ψ v = Ψ b := ⟨b, rfl⟩
    dsimp only [f]
    rw [dif_pos hex]
    exact (key (Classical.choose hex) b).mpr (Classical.choose_spec hex)
  have hcomp : (boxPts N m).image q = (boxPts N m).image (f ∘ Ψ) :=
    Finset.image_congr (fun b hb => by
      show q b = f (Ψ b)
      exact (hf b hb).symm)
  calc boxClassCount N ρ M m
      = ((boxPts N m).image q).card := rfl
    _ = ((boxPts N m).image (f ∘ Ψ)).card := by rw [hcomp]
    _ = (((boxPts N m).image Ψ).image f).card := by rw [Finset.image_image]
    _ ≤ ((boxPts N m).image Ψ).card := Finset.card_image_le

end Work.BW

end

/- SOURCE: Submission.Work.BW.boxImage_card_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Counting bound: if on the box `∏ᵢ [0, mᵢ]` the `c`-th coordinate of `Ψ` is bounded in absolute value by `K c · sup m`, then the number of distinct values of `Ψ` on the box is at most `∏_c (2 (K c · sup m) + 1)` (the values lie in a product of intervals holding that many integers). -/
theorem boxImage_card_le {N ρ : ℕ} (m : Fin N → ℕ)
    (Ψ : (Fin N → ℤ) →ₗ[ℤ] (Fin (N - ρ) → ℤ)) (K : Fin (N - ρ) → ℕ)
    (h : ∀ b ∈ boxPts N m, ∀ c, |(Ψ b) c| ≤ (K c : ℤ) * ((Finset.univ.sup m : ℕ) : ℤ)) :
    ((boxPts N m).image Ψ).card ≤ ∏ c, (2 * (K c * Finset.univ.sup m) + 1) := by
  classical
  -- Abbreviate `S = sup m`, the side length controlling the coordinate bounds.
  set S : ℕ := Finset.univ.sup m with hS
  -- Each coordinate of `Ψ b` is bounded by `↑(K c * S)`.
  have hbound : ∀ b ∈ boxPts N m, ∀ c, |(Ψ b) c| ≤ ((K c * S : ℕ) : ℤ) := by
    intro b hb c
    have h1 := h b hb c
    simpa [Nat.cast_mul] using h1
  -- Hence the image of the box under `Ψ` lies in the product of the integer intervals
  -- `[-(K c · S), K c · S]`, each holding `2 (K c · S) + 1` integers.
  have hsub : (boxPts N m).image Ψ ⊆
      Fintype.piFinset (fun c => Finset.Icc (-(((K c * S : ℕ) : ℤ))) ((K c * S : ℕ) : ℤ)) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    rw [Fintype.mem_piFinset]
    intro c
    rw [Finset.mem_Icc]
    exact abs_le.mp (hbound b hb c)
  calc ((boxPts N m).image Ψ).card
      ≤ (Fintype.piFinset (fun c => Finset.Icc (-(((K c * S : ℕ) : ℤ))) ((K c * S : ℕ) : ℤ))).card :=
        Finset.card_le_card hsub
    _ = ∏ c, (Finset.Icc (-(((K c * S : ℕ) : ℤ))) ((K c * S : ℕ) : ℤ)).card :=
        Fintype.card_piFinset _
    _ = ∏ c, (2 * (K c * S) + 1) := by
        apply Finset.prod_congr rfl
        intro c _
        rw [Int.card_Icc]
        have : (↑(K c * S) + 1 - -(↑(K c * S)) : ℤ) = ((2 * (K c * S) + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [this, Int.toNat_natCast]

end Work.BW

end

/- SOURCE: Submission.Work.BW.boxClass_upper -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-!
# Polynomial upper bound for the number of classes of the ray box

Given a primitive system `M : Fin ρ → Fin N → ℤ` (rows `ℚ`-linearly independent and spanning a
saturated sublattice of `ℤ^N`) and `D : Fin (N+1) →₀ ℕ`, the number of classes of the box
`∏ᵢ [0, t·D_{i+1}]` modulo the row lattice grows at most like `t^{N-ρ}`.

The proof builds an explicit `ℤ`-linear reduction map `boxMap M J hJ : ℤ^N → ℤ^{N-ρ}` with
kernel exactly the row lattice, using the adjugate of a non-singular `ρ × ρ` minor of `M` on a
column set `J`; the map sends `b` to the `Jᶜ`-coordinates of `δ·b - u·M`, where `δ = det (M|_J)`
and `u = adj(M|_J)ᵀ · b|_J`. Its coordinates on the box are bounded linearly in `t`, whence the
`t^{N-ρ}` growth.
-/

section Defs

/-- The complement of `J` has `N - ρ` elements. -/
theorem card_compl_eq {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) : Jᶜ.card = N - ρ := by
  rw [Finset.card_compl, Fintype.card_fin, hJ]

/-- The increasing enumeration of the complement of `J`. -/
noncomputable abbrev compEmb {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) :
    Fin (N - ρ) ↪o Fin N :=
  (Jᶜ).orderEmbOfFin (card_compl_eq J hJ)

/-- Membership in `Jᶜ` of the complement embedding. -/
lemma compEmb_mem {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) (c : Fin (N - ρ)) :
    compEmb J hJ c ∈ Jᶜ :=
  Finset.orderEmbOfFin_mem _ _ c

/-- Every element of `Jᶜ` is a value of the complement embedding. -/
lemma exists_compEmb_eq {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) {i : Fin N}
    (hi : i ∈ Jᶜ) : ∃ c : Fin (N - ρ), compEmb J hJ c = i := by
  have h : i ∈ Finset.image (compEmb J hJ) Finset.univ := by
    rw [Finset.image_orderEmbOfFin_univ (Jᶜ) (card_compl_eq J hJ)]
    exact hi
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
  exact ⟨a, ha⟩

/-- Every element of `J` is a value of the enumeration of `J`. -/
lemma exists_orderEmb_eq {N ρ : ℕ} (J : Finset (Fin N)) (hJ : J.card = ρ) {i : Fin N}
    (hi : i ∈ J) : ∃ a : Fin ρ, J.orderEmbOfFin hJ a = i := by
  have h : i ∈ Finset.image (J.orderEmbOfFin hJ) Finset.univ := by
    rw [Finset.image_orderEmbOfFin_univ J hJ]
    exact hi
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
  exact ⟨a, ha⟩

/-- The `ρ × ρ` matrix of the rows of `M` on the columns `J` (in increasing order). -/
abbrev colMat {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (J : Finset (Fin N)) (hJ : J.card = ρ) :
    Matrix (Fin ρ) (Fin ρ) ℤ := fun a b => M a (J.orderEmbOfFin hJ b)

/-- The adjugate of `colMat`. -/
abbrev adjMat {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (J : Finset (Fin N)) (hJ : J.card = ρ) :
    Matrix (Fin ρ) (Fin ρ) ℤ := (colMat M J hJ).adjugate

/-- The reduction map `Ψ : ℤ^N → ℤ^{N-ρ}` attached to the minor of `M` on the columns `J`:
`Ψ b` is the `Jᶜ`-part of `δ·b - u·M`, with `δ = det (M|_J)` and `u = adj(M|_J)ᵀ · b|_J`. -/
noncomputable def boxMap {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (J : Finset (Fin N)) (hJ : J.card = ρ) :
    (Fin N → ℤ) →ₗ[ℤ] (Fin (N - ρ) → ℤ) :=
  let eJ : Fin ρ ↪o Fin N := J.orderEmbOfFin hJ
  let eC : Fin (N - ρ) ↪o Fin N := compEmb J hJ
  let A : Matrix (Fin ρ) (Fin ρ) ℤ := fun a b => M a (eJ b)
  let adj : Matrix (Fin ρ) (Fin ρ) ℤ := A.adjugate
  LinearMap.pi (fun c : Fin (N - ρ) =>
    (A.det) • LinearMap.proj (R := ℤ) (φ := fun _ : Fin N => ℤ) (eC c) -
      ∑ a : Fin ρ, (M a (eC c)) •
        (∑ a' : Fin ρ, (adj a' a) • LinearMap.proj (R := ℤ) (φ := fun _ : Fin N => ℤ) (eJ a')))

/-- Evaluation formula for `boxMap`. -/
lemma boxMap_apply {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (J : Finset (Fin N)) (hJ : J.card = ρ)
    (b : Fin N → ℤ) (c : Fin (N - ρ)) :
    boxMap M J hJ b c = (minorJ M J hJ) * b (compEmb J hJ c) -
      ∑ a : Fin ρ, M a (compEmb J hJ c) *
        (∑ a' : Fin ρ, (adjMat M J hJ) a' a * b (J.orderEmbOfFin hJ a')) := by
  simp only [boxMap, compEmb, minorJ, adjMat, LinearMap.pi_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]

/-- The `J`-coordinates of `δ·b` are recovered from the row combination `u·M`. -/
lemma boxMap_Jcoord {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (J : Finset (Fin N)) (hJ : J.card = ρ)
    (b : Fin N → ℤ) (a' : Fin ρ) :
    ∑ a : Fin ρ, M a (J.orderEmbOfFin hJ a') *
      (∑ i : Fin ρ, (adjMat M J hJ) i a * b (J.orderEmbOfFin hJ i)) =
    (minorJ M J hJ) * b (J.orderEmbOfFin hJ a') := by
  have hkey : ∀ i : Fin ρ,
      (adjMat M J hJ * colMat M J hJ) i a' = (minorJ M J hJ) * (if i = a' then 1 else 0) := by
    intro i
    rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rfl
  have hmul_apply : ∀ i : Fin ρ,
      (∑ a : Fin ρ, (adjMat M J hJ) i a * M a (J.orderEmbOfFin hJ a'))
        = (minorJ M J hJ) * (if i = a' then 1 else 0) := by
    intro i
    rw [← hkey i, Matrix.mul_apply]
  calc ∑ a : Fin ρ, M a (J.orderEmbOfFin hJ a') *
        (∑ i : Fin ρ, (adjMat M J hJ) i a * b (J.orderEmbOfFin hJ i))
      = ∑ i : Fin ρ, (∑ a : Fin ρ, (adjMat M J hJ) i a * M a (J.orderEmbOfFin hJ a')) *
          b (J.orderEmbOfFin hJ i) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun a _ => ?_)
        ring
    _ = (minorJ M J hJ) * b (J.orderEmbOfFin hJ a') := by
        simp only [hmul_apply]
        rw [Finset.sum_eq_single a']
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ a') h

/-- The rows of `M` lie in the kernel of `boxMap`. -/
lemma boxMap_row_mem {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (J : Finset (Fin N)) (hJ : J.card = ρ)
    (j : Fin ρ) : boxMap M J hJ (M j) = 0 := by
  funext c
  simp only [Pi.zero_apply]
  rw [boxMap_apply]
  have hkey : ∀ a : Fin ρ,
      (∑ a' : Fin ρ, (adjMat M J hJ) a' a * M j (J.orderEmbOfFin hJ a'))
        = (minorJ M J hJ) * (if j = a then 1 else 0) := by
    intro a
    have h2 := congr_fun (congr_fun (Matrix.mul_adjugate (colMat M J hJ)) j) a
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, colMat] at h2
    rw [Finset.sum_congr rfl (fun a' (_ : a' ∈ Finset.univ) => mul_comm _ _)]
    exact h2
  have hpt : ∀ a : Fin ρ, M a (compEmb J hJ c) * ((minorJ M J hJ) * (if j = a then 1 else 0))
      = if j = a then (minorJ M J hJ) * M a (compEmb J hJ c) else 0 := by
    intro a
    by_cases h : j = a <;> simp [h, mul_comm]
  have hsum : (∑ a : Fin ρ, M a (compEmb J hJ c) * ((minorJ M J hJ) * (if j = a then 1 else 0)))
      = (minorJ M J hJ) * M j (compEmb J hJ c) := by
    rw [Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hpt a)]
    rw [Finset.sum_ite_eq Finset.univ j]
    simp
  simp only [hkey, hsum]
  ring

/-- The kernel of `boxMap` is exactly the row lattice, for a primitive system (the saturation
hypothesis is used here). -/
theorem boxMap_ker {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) (J : Finset (Fin N))
    (hJ : J.card = ρ) (hΔ : minorJ M J hJ ≠ 0) :
    LinearMap.ker (boxMap M J hJ) = rowLat N ρ M := by
  refine le_antisymm ?_ ?_
  · intro b hb
    rw [LinearMap.mem_ker] at hb
    have hvec : (minorJ M J hJ) • b =
        ∑ a : Fin ρ,
          (∑ a' : Fin ρ, (adjMat M J hJ) a' a * b (J.orderEmbOfFin hJ a')) • (M a) := by
      funext i
      rcases Finset.mem_union.mp (show i ∈ J ∪ Jᶜ by simp) with hi | hi
      · obtain ⟨a', -, rfl⟩ := exists_orderEmb_eq J hJ hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simpa [mul_comm, mul_left_comm, mul_assoc] using (boxMap_Jcoord M J hJ b a').symm
      · obtain ⟨c, rfl⟩ := exists_compEmb_eq J hJ hi
        have hc := congr_fun hb c
        rw [boxMap_apply] at hc
        have hc' : (minorJ M J hJ) * b (compEmb J hJ c) =
            ∑ a : Fin ρ, M a (compEmb J hJ c) *
              (∑ a' : Fin ρ, (adjMat M J hJ) a' a * b (J.orderEmbOfFin hJ a')) :=
          sub_eq_zero.mp hc
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hc']
        exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
    have hmem : (minorJ M J hJ) • b ∈ rowLat N ρ M := by
      rw [hvec]
      exact Submodule.sum_mem _ (fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
    exact hM.2 b (minorJ M J hJ) hΔ hmem
  · rw [rowLat, Submodule.span_le]
    rintro x ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (boxMap_row_mem M J hJ j)

/-- The constant of the coordinate bound for `boxMap`. -/
noncomputable abbrev boxMapK {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (J : Finset (Fin N))
    (hJ : J.card = ρ) (c : Fin (N - ρ)) : ℤ :=
  |minorJ M J hJ| + ∑ a : Fin ρ, (∑ a' : Fin ρ, |adjMat M J hJ a' a|) * |M a (compEmb J hJ c)|

lemma boxMapK_nonneg {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (J : Finset (Fin N)) (hJ : J.card = ρ)
    (c : Fin (N - ρ)) : 0 ≤ boxMapK M J hJ c := by
  rw [boxMapK]
  exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun a _ =>
    mul_nonneg (Finset.sum_nonneg (fun a' _ => abs_nonneg _)) (abs_nonneg _)))

/-- Coordinates of box points under the box map. -/
lemma boxPts_bounds {N : ℕ} {m : Fin N → ℕ} {b : Fin N → ℤ} (hb : b ∈ boxPts N m) :
    ∀ i, 0 ≤ b i ∧ b i ≤ (m i : ℤ) := by
  rw [boxPts] at hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  intro i
  have h1 := (Finset.mem_pi.mp hx) i (Finset.mem_univ i)
  have h2 : x i (Finset.mem_univ i) ≤ m i := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr h2⟩

/-- Coordinate bound: on the box `∏ᵢ [0, mᵢ]` the coordinates of `boxMap` are bounded by
`boxMapK · sup m`. -/
lemma boxMap_coord_bound {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (J : Finset (Fin N)) (hJ : J.card = ρ)
    {m : Fin N → ℕ} {b : Fin N → ℤ} (hb : b ∈ boxPts N m) (c : Fin (N - ρ)) :
    |boxMap M J hJ b c| ≤ boxMapK M J hJ c * ((Finset.univ.sup m : ℕ) : ℤ) := by
  set S : ℤ := ((Finset.univ.sup m : ℕ) : ℤ) with hSdef
  have hS : 0 ≤ S := Int.natCast_nonneg _
  have hbnd := boxPts_bounds hb
  have hle : ∀ i : Fin N, b i ≤ S := by
    intro i
    have h1 : (m i : ℤ) ≤ S := by
      rw [hSdef]; exact_mod_cast Finset.le_sup (f := m) (Finset.mem_univ i)
    exact le_trans (hbnd i).2 h1
  have habs : ∀ i : Fin N, |b i| ≤ S := by
    intro i
    rw [abs_le]
    exact ⟨by linarith [(hbnd i).1, hS], hle i⟩
  have hinner : ∀ a : Fin ρ,
      |∑ a' : Fin ρ, (adjMat M J hJ) a' a * b (J.orderEmbOfFin hJ a')|
        ≤ (∑ a' : Fin ρ, |(adjMat M J hJ) a' a|) * S := by
    intro a
    calc |∑ a' : Fin ρ, (adjMat M J hJ) a' a * b (J.orderEmbOfFin hJ a')|
        ≤ ∑ a' : Fin ρ, |(adjMat M J hJ) a' a * b (J.orderEmbOfFin hJ a')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a' : Fin ρ, |(adjMat M J hJ) a' a| * |b (J.orderEmbOfFin hJ a')| := by
          simp [abs_mul]
      _ ≤ ∑ a' : Fin ρ, |(adjMat M J hJ) a' a| * S :=
          Finset.sum_le_sum (fun a' _ => mul_le_mul_of_nonneg_left (habs _) (abs_nonneg _))
      _ = (∑ a' : Fin ρ, |(adjMat M J hJ) a' a|) * S := (Finset.sum_mul _ _ _).symm
  have step1 : |(minorJ M J hJ) * b (compEmb J hJ c) -
      ∑ a, M a (compEmb J hJ c) *
        (∑ a', (adjMat M J hJ) a' a * b (J.orderEmbOfFin hJ a'))|
      ≤ |(minorJ M J hJ) * b (compEmb J hJ c)| +
        |∑ a, M a (compEmb J hJ c) *
          (∑ a', (adjMat M J hJ) a' a * b (J.orderEmbOfFin hJ a'))| := by
    have h := abs_add_le ((minorJ M J hJ) * b (compEmb J hJ c))
      (-(∑ a, M a (compEmb J hJ c) *
        (∑ a', (adjMat M J hJ) a' a * b (J.orderEmbOfFin hJ a'))))
    rw [abs_neg] at h
    simpa [sub_eq_add_neg] using h
  have key : |boxMap M J hJ b c| ≤ |minorJ M J hJ| * S +
      ∑ a : Fin ρ, |M a (compEmb J hJ c)| *
        ((∑ a' : Fin ρ, |(adjMat M J hJ) a' a|) * S) := by
    rw [boxMap_apply]
    refine le_trans step1 (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (habs _) (abs_nonneg _)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine Finset.sum_le_sum (fun a _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hinner a) (abs_nonneg _)
  refine le_trans key ?_
  rw [boxMapK]
  have hsum : (∑ a : Fin ρ, |M a (compEmb J hJ c)| *
        ((∑ a' : Fin ρ, |(adjMat M J hJ) a' a|) * S))
      = (∑ a : Fin ρ, (∑ a' : Fin ρ, |(adjMat M J hJ) a' a|) *
          |M a (compEmb J hJ c)|) * S := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [hsum]
  apply le_of_eq
  ring_nf

/-- A non-singular maximal minor exists for a matrix with linearly independent rows. -/
lemma minorJ_exists_ne_zero {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ)
    (hlin : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    ∃ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 := by
  obtain ⟨J, hJ, hdet⟩ :=
    exists_det_submatrix_ne_zero (K := ℚ) (A := fun j i => (M j i : ℚ)) hlin
  refine ⟨J, hJ, fun h0 => hdet ?_⟩
  have hcast : ((minorJ M J hJ : ℤ) : ℚ)
      = (Matrix.submatrix (fun j i => (M j i : ℚ)) id (J.orderEmbOfFin hJ)).det := by
    have h1 : (Matrix.map (colMat M J hJ) (Int.castRingHom ℚ)).det
        = (Matrix.submatrix (fun j i => (M j i : ℚ)) id (J.orderEmbOfFin hJ)).det := by
      congr 1
    rw [← h1]
    exact Int.cast_det (colMat M J hJ)
  rw [h0, Int.cast_zero] at hcast
  exact hcast.symm

end Defs

/-- Polynomial upper bound for the number of classes of the ray box: for a primitive system `M : Fin ρ → Fin N → ℤ` and `D : Fin (N+1) →₀ ℕ` there is `C : ℚ` with `#(box ∏ᵢ[0, t·D_{i+1}] mod rowLat M) ≤ C · t^{N-ρ}` for all `t ≥ 1`. (Use `Φ : ℤ^N → ℤ^{N-ρ}` with kernel the row lattice; the classes are the values `Φ b`, so the count is at most `∏_k (1 + ∑ᵢ t·D_{i+1}·|Φ(eᵢ)_k|)`; you may import `Submission.Work.BW.rowLat_quotient` if it is available, otherwise prove the existence of `Φ` inline.) -/
theorem boxClass_upper {N ρ : ℕ} (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) (D : Fin (N + 1) →₀ ℕ) :
    ∃ C : ℚ, ∀ t : ℕ, 1 ≤ t →
      (boxClassCount N ρ M (fun i => t * D i.succ) : ℚ) ≤ C * (t : ℚ) ^ (N - ρ) := by
  obtain ⟨J, hJ, hΔ⟩ := minorJ_exists_ne_zero M hM.1
  set Dm : ℕ := Finset.univ.sup (fun i : Fin N => D i.succ) with hDm
  refine ⟨∏ c : Fin (N - ρ), (((2 * ((boxMapK M J hJ c).toNat * Dm) + 1 : ℕ)) : ℚ), ?_⟩
  intro t ht
  set m : Fin N → ℕ := fun i => t * D i.succ with hm
  have hker := boxMap_ker M hM J hJ hΔ
  have hcoord : ∀ b ∈ boxPts N m, ∀ c : Fin (N - ρ),
      |(boxMap M J hJ b) c| ≤ ((((boxMapK M J hJ c).toNat : ℕ)) : ℤ) *
        ((Finset.univ.sup m : ℕ) : ℤ) := by
    intro b hb c
    have hK : ((((boxMapK M J hJ c).toNat : ℕ)) : ℤ) = boxMapK M J hJ c :=
      Int.toNat_of_nonneg (boxMapK_nonneg M J hJ c)
    rw [hK]
    exact boxMap_coord_bound M J hJ hb c
  have h1 := boxClassCount_le_image M (boxMap M J hJ) hker m
  have h2 := boxImage_card_le m (boxMap M J hJ) (fun c => (boxMapK M J hJ c).toNat) hcoord
  have hsup : Finset.univ.sup m ≤ t * Dm := by
    rw [Finset.sup_le_iff]
    intro i _
    show t * D i.succ ≤ t * Dm
    exact Nat.mul_le_mul_left t (by
      rw [hDm]
      exact Finset.le_sup (f := fun i : Fin N => D i.succ) (Finset.mem_univ i))
  have h3 : ∀ c : Fin (N - ρ),
      2 * ((boxMapK M J hJ c).toNat * Finset.univ.sup m) + 1
        ≤ (2 * ((boxMapK M J hJ c).toNat * Dm) + 1) * t := by
    intro c
    have hA : 2 * ((boxMapK M J hJ c).toNat * Finset.univ.sup m)
        ≤ 2 * ((boxMapK M J hJ c).toNat * Dm) * t := by
      calc 2 * ((boxMapK M J hJ c).toNat * Finset.univ.sup m)
          ≤ 2 * ((boxMapK M J hJ c).toNat * (t * Dm)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hsup)
        _ = 2 * ((boxMapK M J hJ c).toNat * Dm) * t := by ring
    calc 2 * ((boxMapK M J hJ c).toNat * Finset.univ.sup m) + 1
        ≤ 2 * ((boxMapK M J hJ c).toNat * Dm) * t + t := Nat.add_le_add hA ht
      _ = (2 * ((boxMapK M J hJ c).toNat * Dm) + 1) * t := by ring
  have h4 : (∏ c : Fin (N - ρ), (2 * ((boxMapK M J hJ c).toNat * Finset.univ.sup m) + 1))
      ≤ ∏ c : Fin (N - ρ), ((2 * ((boxMapK M J hJ c).toNat * Dm) + 1) * t) :=
    Finset.prod_le_prod' (fun c _ => h3 c)
  have h5 : (∏ c : Fin (N - ρ), ((2 * ((boxMapK M J hJ c).toNat * Dm) + 1) * t))
      = (∏ c : Fin (N - ρ), (2 * ((boxMapK M J hJ c).toNat * Dm) + 1)) * t ^ (N - ρ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h6 : (((∏ c : Fin (N - ρ),
        ((2 * ((boxMapK M J hJ c).toNat * Dm) + 1) * t)) : ℕ) : ℚ)
      = (∏ c : Fin (N - ρ), ((2 * ((boxMapK M J hJ c).toNat * Dm) + 1 : ℕ) : ℚ)) *
        (t : ℚ) ^ (N - ρ) := by
    rw [h5]
    push_cast
    ring
  calc (boxClassCount N ρ M m : ℚ)
      ≤ (((boxPts N m).image (boxMap M J hJ)).card : ℚ) := by exact_mod_cast h1
    _ ≤ (((∏ c : Fin (N - ρ),
          (2 * ((boxMapK M J hJ c).toNat * Finset.univ.sup m) + 1)) : ℕ) : ℚ) := by
        exact_mod_cast h2
    _ ≤ (((∏ c : Fin (N - ρ),
          ((2 * ((boxMapK M J hJ c).toNat * Dm) + 1) * t)) : ℕ) : ℚ) := by exact_mod_cast h4
    _ = (∏ c : Fin (N - ρ), ((2 * ((boxMapK M J hJ c).toNat * Dm) + 1 : ℕ) : ℚ)) *
          (t : ℚ) ^ (N - ρ) := h6

end Work.BW

end

/- SOURCE: Submission.Work.BW.natDegree_le_of_eventually_le_pow -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter

namespace Work.BW

/-- A polynomial over `ℚ` that is eventually positive and eventually bounded above by `C·t^n`
along the naturals has degree at most `n`. -/
theorem natDegree_le_of_eventually_le_pow {p : Polynomial ℚ} {n : ℕ} {C : ℚ}
    (hpos : ∀ᶠ t : ℕ in Filter.atTop, 0 < p.eval (t : ℚ))
    (hupper : ∀ᶠ t : ℕ in Filter.atTop, p.eval (t : ℚ) ≤ C * (t : ℚ) ^ n) :
    p.natDegree ≤ n := by
  by_contra hcon
  have hlt : n < p.natDegree := not_le.mp hcon
  have hp_ne : p ≠ 0 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpos
    intro h
    have := hN N le_rfl
    rw [h] at this
    simp at this
  have hdeg_pos : 0 < p.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  -- The leading coefficient of `p` is positive, since `p` is eventually positive.
  have hlc_pos : 0 < p.leadingCoeff := by
    by_contra hle'
    have hle : p.leadingCoeff ≤ 0 := le_of_not_gt hle'
    have hb : Tendsto (fun x : ℚ => p.eval x) atTop atBot :=
      Polynomial.tendsto_atBot_of_leadingCoeff_nonpos p hdeg_pos hle
    have hb2 : ∀ᶠ t : ℕ in atTop, p.eval (t : ℚ) < 0 :=
      (hb.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_lt_atBot (0 : ℚ))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hb2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpos
    have h1 := hM (max N M) (le_max_right _ _)
    have h2 := hN (max N M) (le_max_left _ _)
    linarith
  -- Subtract `C * X ^ n`; the result has the same degree and leading coefficient as `p`.
  have hq_deg_le : (Polynomial.C C * Polynomial.X ^ n).natDegree < p.natDegree :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le C n) hlt
  have hq_deg : (p - Polynomial.C C * Polynomial.X ^ n).natDegree = p.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt hq_deg_le
  have hdeg_lt : (Polynomial.C C * Polynomial.X ^ n).degree < p.degree :=
    lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le n C)
      (by rw [Polynomial.degree_eq_natDegree hp_ne]; exact WithBot.coe_lt_coe.mpr hlt)
  have hq_lc : (p - Polynomial.C C * Polynomial.X ^ n).leadingCoeff = p.leadingCoeff :=
    Polynomial.leadingCoeff_sub_of_degree_lt hdeg_lt
  have hq_deg_pos : 0 < (p - Polynomial.C C * Polynomial.X ^ n).degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hq_deg]; omega)
  have hq_tendsto :
      Tendsto (fun t : ℕ => (p - Polynomial.C C * Polynomial.X ^ n).eval (t : ℚ)) atTop atTop :=
    (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (p - Polynomial.C C * Polynomial.X ^ n)
      hq_deg_pos (by rw [hq_lc]; exact le_of_lt hlc_pos)).comp
        tendsto_natCast_atTop_atTop
  have hev_pos :
      ∀ᶠ t : ℕ in atTop, 0 < (p - Polynomial.C C * Polynomial.X ^ n).eval (t : ℚ) :=
    hq_tendsto.eventually (Filter.eventually_gt_atTop (0 : ℚ))
  have hev_nonpos :
      ∀ᶠ t : ℕ in atTop, (p - Polynomial.C C * Polynomial.X ^ n).eval (t : ℚ) ≤ 0 := by
    filter_upwards [hupper] with t ht
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    linarith
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_nonpos
  have h1 := hM (max N M) (le_max_right _ _)
  have h2 := hN (max N M) (le_max_left _ _)
  linarith

end Work.BW

end

/- SOURCE: Submission.Work.BW.le_natDegree_of_eventually_le_pow -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A polynomial over `ℚ` that is eventually bounded below by `c·t^n` with `c > 0`
along the naturals has degree at least `n`. -/
theorem le_natDegree_of_eventually_le_pow {p : Polynomial ℚ} {n : ℕ} {c : ℚ} (hc : 0 < c)
    (hlower : ∀ᶠ t : ℕ in Filter.atTop, c * (t : ℚ) ^ n ≤ p.eval (t : ℚ)) :
    n ≤ p.natDegree := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have heval : ∀ x : ℚ, (Polynomial.C c * Polynomial.X ^ n).eval x = c * x ^ n := fun x => by simp
  -- Reinterpret the lower bound as a comparison with the polynomial `c·X^n`.
  have hle : ∀ᶠ t : ℕ in Filter.atTop,
      (Polynomial.C c * Polynomial.X ^ n).eval (t : ℚ) ≤ p.eval (t : ℚ) := by
    filter_upwards [hlower] with t ht
    rwa [heval]
  -- That polynomial is nonnegative on the naturals because `c > 0`.
  have hQ : ∀ᶠ t : ℕ in Filter.atTop,
      0 ≤ (Polynomial.C c * Polynomial.X ^ n).eval (t : ℚ) := by
    filter_upwards with t
    rw [heval]
    positivity
  have h := poly_natDegree_eventually_le hle hQ
  rwa [Polynomial.natDegree_C_mul_X_pow n c hcne] at h

end Work.BW

end

/- SOURCE: Submission.Work.BW.natDegree_eq_of_bounds -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- A polynomial bounded above by `C·t^n` for all `t ≥ 1` and below by `c·t^n` (`c > 0`) for all large `t` has degree exactly `n`. -/
theorem natDegree_eq_of_bounds {q : Polynomial ℚ} {n : ℕ} {c : ℚ} (hc : 0 < c)
    (hupper : ∃ C : ℚ, ∀ t : ℕ, 1 ≤ t → q.eval (t : ℚ) ≤ C * (t : ℚ) ^ n)
    (hlower : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → c * (t : ℚ) ^ n ≤ q.eval (t : ℚ)) :
    q.natDegree = n := by
  obtain ⟨C, hC⟩ := hupper
  obtain ⟨T, hT⟩ := hlower
  -- Reinterpret both one-sided bounds as eventual statements along `atTop`.
  have hlow_ev : ∀ᶠ t : ℕ in Filter.atTop, c * (t : ℚ) ^ n ≤ q.eval (t : ℚ) :=
    Filter.eventually_atTop.mpr ⟨T, fun t ht => hT t ht⟩
  have hup_ev : ∀ᶠ t : ℕ in Filter.atTop, q.eval (t : ℚ) ≤ C * (t : ℚ) ^ n :=
    Filter.eventually_atTop.mpr ⟨1, fun t ht => hC t ht⟩
  -- The lower bound forces eventual positivity of `q` on the naturals.
  have hpos : ∀ᶠ t : ℕ in Filter.atTop, 0 < q.eval (t : ℚ) := by
    filter_upwards [hlow_ev, Filter.eventually_ge_atTop (max 1 T)] with t hl ht
    have ht1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast le_trans (le_max_left 1 T) ht
    have hpow : (1 : ℚ) ≤ (t : ℚ) ^ n := one_le_pow₀ ht1
    have hcpos : 0 < c * (t : ℚ) ^ n := mul_pos hc (lt_of_lt_of_le zero_lt_one hpow)
    linarith
  exact le_antisymm (natDegree_le_of_eventually_le_pow hpos hup_ev)
    (le_natDegree_of_eventually_le_pow hc hlow_ev)

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayPoly_eval_upper -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-!
# Upper bound for the ray Hilbert polynomial

`rayPoly_eval_upper`: writing `k = [ε = false] + ρ` for the codimension of the subgroup
`G' = 0 × ker 𝒵` resp. `G_a × ker 𝒵` in `G_a × G_m^N`, the ray Hilbert polynomial `q` of the
closure of `G'` satisfies `q(t) ≤ C·t^{N+1-k}` for all `t ≥ 1`.

The proof has two halves.

* For `t ≥ max T₀ 1` (where `T₀` is where `q` starts computing the ray Hilbert function), the
  hypothesis `hcount` expresses `rayHilb` through the number of classes of the ray box, which
  grows at most linearly by `boxClass_upper`.  The factor `t·D₀+1` contributes at most one extra
  power of `t` in the `ε = true` case.
* The finitely many `t < max T₀ 1` are absorbed into the constant, since `t^n ≥ 1` for `t ≥ 1`.
-/

/-- Absorbing the finitely many values below a threshold: if `g t ≤ C₀·t^e` for `t ≥ T` (with
`1 ≤ T`), then `g t ≤ C·t^e` for **all** `t ≥ 1`, the finitely many `t < T` contributing to `C`.
Only `t^e ≥ 1` for `t ≥ 1` is used. -/
lemma le_pow_of_forall_le_pow {e : ℕ} (g : ℕ → ℚ) (C₀ : ℚ) {T : ℕ} (hT : 1 ≤ T)
    (hbig : ∀ t : ℕ, T ≤ t → g t ≤ C₀ * (t : ℚ) ^ e) :
    ∃ C : ℚ, ∀ t : ℕ, 1 ≤ t → g t ≤ C * (t : ℚ) ^ e := by
  let S : ℚ := (Finset.range T).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ g
  refine ⟨max 0 (max C₀ S), ?_⟩
  intro t ht
  rcases lt_or_ge t T with h | h
  · have h1 : g t ≤ S := Finset.le_sup' _ (Finset.mem_range.mpr h)
    have h2 : S ≤ max 0 (max C₀ S) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h3 : (0 : ℚ) ≤ max 0 (max C₀ S) := le_max_left _ _
    have h4 : (1 : ℚ) ≤ (t : ℚ) ^ e := one_le_pow₀ (by exact_mod_cast ht)
    calc g t ≤ max 0 (max C₀ S) := le_trans h1 h2
      _ = max 0 (max C₀ S) * 1 := (mul_one _).symm
      _ ≤ max 0 (max C₀ S) * (t : ℚ) ^ e := mul_le_mul_of_nonneg_left h4 h3
  · have h1 := hbig t h
    have h2 : C₀ ≤ max 0 (max C₀ S) := le_trans (le_max_left _ _) (le_max_right _ _)
    calc g t ≤ C₀ * (t : ℚ) ^ e := h1
      _ ≤ max 0 (max C₀ S) * (t : ℚ) ^ e :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (Nat.cast_nonneg t) e)

/-- A primitive system `M : Fin ρ → Fin N → ℤ` can only exist for `ρ ≤ N` (its rows are
`ℚ`-linearly independent vectors of `ℚ^N`). -/
lemma card_le_of_primSys {N ρ : ℕ} {M : Fin ρ → Fin N → ℤ} (hM : PrimSys M) : ρ ≤ N := by
  have h1 : Fintype.card (Fin ρ) ≤ Module.finrank ℚ (Fin N → ℚ) :=
    LinearIndependent.fintype_card_le_finrank hM.1
  simpa using h1

/-- Upper bound for the ray Hilbert polynomial of `subIdeal N ρ ε M`: if the ray Hilbert function is `(t·D₀+1)^ε` times the box class count (`hcount`) and `q` is the ray Hilbert polynomial (`IsRayPoly`), then `q(t) ≤ C·t^{N+1-k}` for all `t ≥ 1`, `k = [ε = false] + ρ`.

Route: for `t ≥ max T₀ 1` combine `hcount` with the proven `Submission.Work.BW.boxClass_upper` (linear growth of the class count) and `t·D₀+1 ≤ t·(D₀+1)`; the finitely many `t < T₀` are absorbed into the constant (all summands of `∑_{t<T₀}|q(t)|` are admissible since `t^n ≥ 1`). -/
theorem rayPoly_eval_upper {N ρ : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) (ε : Bool)
    (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) {q : Polynomial ℚ}
    (hcount : ∀ t : ℕ, rayHilb N D (subIdeal N ρ ε M) t =
      (if ε then t * D 0 + 1 else 1) * boxClassCount N ρ M (fun i => t * D i.succ))
    (hq : IsRayPoly N D (subIdeal N ρ ε M) q) :
    ∃ C : ℚ, ∀ t : ℕ, 1 ≤ t →
      q.eval (t : ℚ) ≤ C * (t : ℚ) ^ (N + 1 - ((if ε then 0 else 1) + ρ)) := by
  -- `hD` is not needed for the bound (the box class count grows linearly for any `D`), but it
  -- is part of the statement; keep it referenced.
  have hDle : ∀ i, 1 ≤ D i := hD
  obtain ⟨C', hC'⟩ := boxClass_upper M hM D
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hq
  have hρN : ρ ≤ N := card_le_of_primSys hM
  cases ε
  · -- `ε = false`: the ray Hilbert function is the box class count itself.
    have hcount₁ : ∀ t : ℕ, rayHilb N D (subIdeal N ρ false M) t =
        1 * boxClassCount N ρ M (fun i => t * D i.succ) := fun t => by simpa using hcount t
    have hexp : N + 1 - (1 + ρ) = N - ρ := by rw [Nat.add_comm 1 ρ, Nat.add_sub_add_right]
    have hbig : ∀ t : ℕ, max T₀ 1 ≤ t →
        q.eval (t : ℚ) ≤ C' * (t : ℚ) ^ (N + 1 - (1 + ρ)) := by
      intro t ht
      have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
      have hTt : T₀ ≤ t := le_trans (le_max_left _ _) ht
      have h1 : q.eval (t : ℚ) =
          (boxClassCount N ρ M (fun i => t * D i.succ) : ℚ) := by
        rw [← hT₀ t hTt, hcount₁ t]
        simp
      rw [h1, hexp]
      exact hC' t ht1
    obtain ⟨C, hC⟩ := le_pow_of_forall_le_pow (fun t => q.eval (t : ℚ)) C'
      (le_max_right (T₀ : ℕ) 1) hbig
    exact ⟨C, fun t ht => hC t ht⟩
  · -- `ε = true`: the extra factor `t·D₀+1` contributes one more power of `t`.
    have hcount₂ : ∀ t : ℕ, rayHilb N D (subIdeal N ρ true M) t =
        (t * D 0 + 1) * boxClassCount N ρ M (fun i => t * D i.succ) := fun t => by
      simpa using hcount t
    have hbig : ∀ t : ℕ, max T₀ 1 ≤ t →
        q.eval (t : ℚ) ≤ (C' * ((D 0 : ℚ) + 1)) * (t : ℚ) ^ (N + 1 - (0 + ρ)) := by
      intro t ht
      have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
      have hTt : T₀ ≤ t := le_trans (le_max_left _ _) ht
      have hB : (boxClassCount N ρ M (fun i => t * D i.succ) : ℚ) ≤ C' * (t : ℚ) ^ (N - ρ) :=
        hC' t ht1
      have hBnn : (0 : ℚ) ≤ (boxClassCount N ρ M (fun i => t * D i.succ) : ℚ) :=
        Nat.cast_nonneg _
      have h1 : q.eval (t : ℚ) = ((t * D 0 + 1 : ℕ) : ℚ) *
          (boxClassCount N ρ M (fun i => t * D i.succ) : ℚ) := by
        rw [← hT₀ t hTt, hcount₂ t]
        push_cast
        ring
      have hfac : ((t * D 0 + 1 : ℕ) : ℚ) ≤ (t : ℚ) * ((D 0 : ℚ) + 1) := by
        have ht1q : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht1
        have hcast : ((t * D 0 + 1 : ℕ) : ℚ) = (t : ℚ) * (D 0 : ℚ) + 1 := by
          push_cast
          ring
        rw [hcast, mul_add, mul_one]
        linarith
      have hstep : ((t : ℚ) * ((D 0 : ℚ) + 1)) * (C' * (t : ℚ) ^ (N - ρ)) =
          (C' * ((D 0 : ℚ) + 1)) * (t : ℚ) ^ (N + 1 - (0 + ρ)) := by
        rw [show N + 1 - (0 + ρ) = (N - ρ) + 1 by omega, pow_succ']
        ring
      calc q.eval (t : ℚ) = ((t * D 0 + 1 : ℕ) : ℚ) *
              (boxClassCount N ρ M (fun i => t * D i.succ) : ℚ) := h1
        _ ≤ ((t : ℚ) * ((D 0 : ℚ) + 1)) * (C' * (t : ℚ) ^ (N - ρ)) :=
            mul_le_mul hfac hB hBnn (by positivity)
        _ = (C' * ((D 0 : ℚ) + 1)) * (t : ℚ) ^ (N + 1 - (0 + ρ)) := hstep
    obtain ⟨C, hC⟩ := le_pow_of_forall_le_pow (fun t => q.eval (t : ℚ))
      (C' * ((D 0 : ℚ) + 1)) (le_max_right (T₀ : ℕ) 1) hbig
    exact ⟨C, fun t ht => hC t ht⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.rayPoly_eval_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped BigOperators

namespace Work.BW

/-- Arithmetic core of `rayPoly_eval_lower`: if `D ≥ 1` coordinatewise, `C ≥ 0`, `J` is a
`ρ`-element subset of `Fin N` (so `ρ ≤ N` and `|Jᶜ| = N - ρ`) and `t ≥ 1`, then
`(t·D₀+1)^{[ε]} · C · ∏_{i∉J}(t·D_{i+1}+1)` dominates
`C · D₀^{[ε]} · ∏_{i∉J} D_{i+1} · t^{N+1-([ε=false]+ρ)}`.

Indeed `t·D₀+1 ≥ t·D₀` (when `ε`) and `∏_{i∉J}(t·D_{i+1}+1) ≥ ∏_{i∉J}(t·D_{i+1}) =
t^{N-ρ}·∏_{i∉J}D_{i+1}`, and `[ε] + (N-ρ) = N+1-([ε=false]+ρ)`. -/
lemma lower_arith_aux {N ρ : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) (ε : Bool)
    (C : ℚ) (hC : 0 ≤ C) (J : Finset (Fin N)) (hJ : J.card = ρ) (t : ℕ) (ht : 1 ≤ t) :
    (C * (if ε then (D 0 : ℚ) else 1) * ∏ i ∈ Jᶜ, (D i.succ : ℚ)) *
        (t : ℚ) ^ (N + 1 - ((if ε then 0 else 1) + ρ))
      ≤ (if ε then (t : ℚ) * (D 0 : ℚ) + 1 else 1) *
          (C * ∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1)) := by
  have hcard : Jᶜ.card = N - ρ := by rw [Finset.card_compl, Fintype.card_fin, hJ]
  obtain hρN : ρ ≤ N := by
    have h := Finset.card_le_univ J
    simp only [Fintype.card_fin] at h
    omega
  have hPnn : (0 : ℚ) ≤ ∏ i ∈ Jᶜ, (D i.succ : ℚ) :=
    Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _)
  have hprod : (t : ℚ) ^ (N - ρ) * (∏ i ∈ Jᶜ, (D i.succ : ℚ))
      ≤ ∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1) := by
    rw [← hcard]
    calc (t : ℚ) ^ (Jᶜ.card) * (∏ i ∈ Jᶜ, (D i.succ : ℚ))
        = ∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1) := by
          refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
          · exact mul_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg _)
          · linarith
  cases ε with
  | false =>
    show (C * 1 * ∏ i ∈ Jᶜ, (D i.succ : ℚ)) * (t : ℚ) ^ (N + 1 - (1 + ρ))
      ≤ 1 * (C * ∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1))
    have hexp : N + 1 - (1 + ρ) = N - ρ := by omega
    rw [hexp]
    calc (C * 1 * ∏ i ∈ Jᶜ, (D i.succ : ℚ)) * (t : ℚ) ^ (N - ρ)
        = C * ((t : ℚ) ^ (N - ρ) * ∏ i ∈ Jᶜ, (D i.succ : ℚ)) := by ring
      _ ≤ C * (∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left hprod hC
      _ = 1 * (C * ∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1)) := by ring
  | true =>
    show (C * (D 0 : ℚ) * ∏ i ∈ Jᶜ, (D i.succ : ℚ)) * (t : ℚ) ^ (N + 1 - (0 + ρ))
      ≤ ((t : ℚ) * (D 0 : ℚ) + 1) * (C * ∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1))
    have hexp : N + 1 - (0 + ρ) = (N - ρ) + 1 := by omega
    rw [hexp, pow_succ]
    have h1 : (t : ℚ) * (D 0 : ℚ) ≤ (t : ℚ) * (D 0 : ℚ) + 1 := by linarith
    have h2 : C * ((t : ℚ) ^ (N - ρ) * (∏ i ∈ Jᶜ, (D i.succ : ℚ)))
        ≤ C * (∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left hprod hC
    have h3 : (0 : ℚ) ≤ C * ((t : ℚ) ^ (N - ρ) * (∏ i ∈ Jᶜ, (D i.succ : ℚ))) :=
      mul_nonneg hC (mul_nonneg (pow_nonneg (Nat.cast_nonneg t) _) hPnn)
    have h4 : (0 : ℚ) ≤ (t : ℚ) * (D 0 : ℚ) + 1 := by positivity
    calc (C * (D 0 : ℚ) * (∏ i ∈ Jᶜ, (D i.succ : ℚ))) * ((t : ℚ) ^ (N - ρ) * (t : ℚ))
        = ((t : ℚ) * (D 0 : ℚ)) *
            (C * ((t : ℚ) ^ (N - ρ) * (∏ i ∈ Jᶜ, (D i.succ : ℚ)))) := by ring
      _ ≤ ((t : ℚ) * (D 0 : ℚ) + 1) * (C * (∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1))) :=
          mul_le_mul h1 h2 h3 h4

/-- Lower bound for the ray Hilbert polynomial of `subIdeal N ρ ε M`: if the ray Hilbert function is `(t·D₀+1)^ε` times the box class count (`hcount`), `q` is the ray Hilbert polynomial, and `J` is a non-singular `ρ`-set of columns (`minorJ M J hJ ≠ 0`), then eventually `q(t) ≥ c_J·t^{N+1-k}` with `c_J = |Δ_J|·D₀^ε·∏_{i∉J} D_{i+1}`, `k = [ε = false] + ρ`.

Route: for `t ≥ max T₀ |Δ_J|` combine `hcount` with the proven `Submission.Work.BW.boxClass_lower` (its size hypothesis `|Δ_J| ≤ m i + 1` holds because `m i = t·D_{i+1}` and `D_{i+1} ≥ 1`), and use `t·D + 1 ≥ t·D`. -/
theorem rayPoly_eval_lower {N ρ : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) (ε : Bool)
    (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) {q : Polynomial ℚ}
    (hcount : ∀ t : ℕ, rayHilb N D (subIdeal N ρ ε M) t =
      (if ε then t * D 0 + 1 else 1) * boxClassCount N ρ M (fun i => t * D i.succ))
    (hq : IsRayPoly N D (subIdeal N ρ ε M) q)
    (J : Finset (Fin N)) (hJ : J.card = ρ) (hΔ : minorJ M J hJ ≠ 0) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (|(minorJ M J hJ : ℚ)| * (if ε then (D 0 : ℚ) else 1) * ∏ i ∈ Jᶜ, (D i.succ : ℚ)) *
        (t : ℚ) ^ (N + 1 - ((if ε then 0 else 1) + ρ)) ≤ q.eval (t : ℚ) := by
  unfold IsRayPoly at hq
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hq
  -- `t` large enough to (i) be in the eventual range of `q` and (ii) satisfy the size
  -- hypothesis of `boxClass_lower`, namely `|Δ_J| ≤ t·D_j + 1` for `j ∈ J`.
  refine ⟨max T₀ (max 1 (minorJ M J hJ).natAbs), fun t ht => ?_⟩
  have ht₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht₁ : 1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htd : (minorJ M J hJ).natAbs ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hbig : ∀ j ∈ J, (minorJ M J hJ).natAbs ≤ (fun i => t * D i.succ) j + 1 := by
    intro j _
    have h1 : t ≤ t * D j.succ :=
      Nat.le_mul_of_pos_right t (by have := hD j.succ; omega)
    show (minorJ M J hJ).natAbs ≤ t * D j.succ + 1
    omega
  have hlow := boxClass_lower M (fun i => t * D i.succ) J hJ hbig
  -- rewrite both `if ε` factors and the product of `Nat`-casts into the `ℚ`-shape
  have hif : (if ε then (t : ℚ) * (D 0 : ℚ) + 1 else 1)
      = ((if ε then t * D 0 + 1 else 1 : ℕ) : ℚ) := by
    cases ε <;> simp
  have hpr : (∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1))
      = ∏ i ∈ Jᶜ, (((t * D i.succ : ℕ) : ℚ) + 1) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    push_cast
    ring
  calc (|(minorJ M J hJ : ℚ)| * (if ε then (D 0 : ℚ) else 1) * ∏ i ∈ Jᶜ, (D i.succ : ℚ)) *
        (t : ℚ) ^ (N + 1 - ((if ε then 0 else 1) + ρ))
      ≤ (if ε then (t : ℚ) * (D 0 : ℚ) + 1 else 1) *
          (|(minorJ M J hJ : ℚ)| * ∏ i ∈ Jᶜ, ((t : ℚ) * (D i.succ : ℚ) + 1)) :=
        lower_arith_aux D hD ε _ (abs_nonneg _) J hJ t ht₁
    _ = ((if ε then t * D 0 + 1 else 1 : ℕ) : ℚ) *
          (|(minorJ M J hJ : ℚ)| * ∏ i ∈ Jᶜ, (((t * D i.succ : ℕ) : ℚ) + 1)) := by
        rw [hif, hpr]
    _ ≤ ((if ε then t * D 0 + 1 else 1 : ℕ) : ℚ) *
          (boxClassCount N ρ M (fun i => t * D i.succ) : ℚ) :=
        mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)
    _ = (rayHilb N D (subIdeal N ρ ε M) t : ℚ) := by
        rw [hcount t, Nat.cast_mul]
    _ = q.eval (t : ℚ) := hT₀ t ht₀

end Work.BW

end

/- SOURCE: Submission.Work.BW.leadingCoeff_lower_of_eventually_lower -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If a polynomial `q` of degree `n` satisfies `q(t) ≥ c·t^n` for all large natural `t`, then `leadingCoeff q ≥ c`.

(Apply `Work.BW.leadingCoeff_le_of_eventually_le` to `p := Polynomial.C c * Polynomial.X ^ n`, whose `natDegree` is `n` when `c ≠ 0` and whose values are `c·t^n`; if `c = 0` use that `q` is eventually nonnegative, hence its leading coefficient is nonnegative, via `Work.BW.eventually_eval_neg_of_leadingCoeff_neg`.) -/
theorem leadingCoeff_lower_of_eventually_lower {q : Polynomial ℚ} {n : ℕ} (hqn : q.natDegree = n)
    {c : ℚ} (h : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → c * (t : ℚ) ^ n ≤ q.eval (t : ℚ)) :
    c ≤ q.leadingCoeff := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    by_contra hcon
    rw [not_le] at hcon
    have hev := eventually_eval_neg_of_leadingCoeff_neg hcon
    rcases h with ⟨T, hT⟩
    rcases (hev.and (Filter.eventually_atTop.2 ⟨T, hT⟩)).exists with ⟨t, ht1, ht2⟩
    simp only [zero_mul] at ht2
    linarith
  · have hlc : (Polynomial.C c * Polynomial.X ^ n : Polynomial ℚ).leadingCoeff = c := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow, mul_one]
    have hpn : (Polynomial.C c * Polynomial.X ^ n : Polynomial ℚ).natDegree = n := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero n Polynomial.X_ne_zero),
        Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
    have hle : (Polynomial.C c * Polynomial.X ^ n : Polynomial ℚ).leadingCoeff ≤ q.leadingCoeff := by
      apply leadingCoeff_le_of_eventually_le (p := Polynomial.C c * Polynomial.X ^ n) (q := q)
      · rw [hpn, hqn]
      · rcases h with ⟨T, hT⟩
        filter_upwards [Filter.eventually_atTop.2 ⟨T, hT⟩] with t ht
        simpa using ht
    rwa [hlc] at hle

end Work.BW

end

/- SOURCE: Submission.Work.BW.subgroup_rayDeg -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `subgroup_rayDeg`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
Definitions: Submission.Work.BW.Defs and Submission.Work.BW.DefsMult (namespace Work.BW).
All 19 nodes of this block are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement in place. The earlier-dispatched nodes (minkowski_basis, etc.) are also live.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name.
Mathlib (pinned) HAS: Lasker (RingTheory/Lasker.lean), associated primes, Krull height, regular sequences (RingTheory/Regular/RegularSequence.lean), the Rees depth theorem (RingTheory/Regular/Depth.lean), graded homogeneous ideals, MvPolynomial weighted homogeneity, and Polynomial.hilbertPoly. It does NOT have Cohen–Macaulay theory, Hilbert–Serre, or multigraded Hilbert polynomials.
Do not weaken numeric constants. If you believe the statement is false, give a concrete counterexample.

===== DESIGN_MULT.md =====
# BW multiplicity block: design (phase 2, 2026-09-27)

This replaces `multiplicity_prop` (BW §10) and `group_reduction` (BW §21) of `bw/DESIGN.md` with a
route through Philippon's zero estimate. The route is P86*, a stepwise form, verified in §1 below.
No other team's Lean was read.

**Sources.**
* Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. SMF 114 (1986)
  355–383. Read in full from the Numdam text (§2–§5).
* BW §10 and §20–21, from the GDZ scan.

**Files in this directory.**
* `DefsMult.lean`: definitions, no `sorry`. Install it as `Submission/Work/BW/DefsMult.lean`,
  importing `Submission.Work.BW.Defs`, in `namespace Work.BW`.
* 19 node statement files. Each ends in `:= by sorry` and has no import or namespace lines.

**Elaboration check.** On 3.144 I built one scratch file: `import Mathlib`,
`import Submission.Work.BW.Defs`, `namespace Work.BW`, then `DefsMult` and all 19 statements. I ran

the workspace. Result: **19 `sorry` warnings, no errors** (Mathlib 5ed2965256). The workspace was
not touched.

---

## 1. P86*: verified

### 1.1 The statement

Take `G = G_a × G_m^N ⊂ (P¹)^{N+1}` and `n = N+1`. Let `A` be the analytic subgroup with Lie
algebra `W`, and let `Σ_1, …, Σ_n` be finite sets, each containing `0`.

**Hypothesis.** `P ≠ 0` has multidegree `D`, and `ord_A P ≥ T_1+⋯+T_n+1` at every point of
`Σ_1+⋯+Σ_n`.

**Conclusion.** There are a connected algebraic subgroup `G' ≠ G` and an index `j ≤ codim G'` with

    C(T_j + ℓ, ℓ) · #((Σ_j + G')/G') · H(G'; D) ≤ H(G; D),     ℓ = dim W − dim(W ∩ Lie G').

This is node `zero_estimate_stepwise`. There it is combined with `subgroup_rayDeg`, which gives
`G' = G_a^ε × ker 𝒵` and bounds `H(G'; D)` below by minors.

### 1.2 Philippon's proof (§5), with the stepwise data marked

The embedding constants are `c_i = 1` here. Def. 4.1 needs formulas of degree `c_i` for
`(h, z) ↦ h + g + Φ(z)`. On each `P¹` factor these are linear:
* `G_a`: `(x₀:x₁) ↦ (x₀ : x₁ + (g+z)x₀)`;
* `G_m`: `(x₀:x₁) ↦ (x₀ : e^{g+z}x₁)`.

A single chart covers `G`. So every `δ^x_{g}P` again has multidegree exactly `D`, and translations
are graded automorphisms of `R`.

**(a) The chain of ideals.** Philippon sets `I_1 = (𝔊, P)` and
`I_r = (𝔊, δ^x_{g}P : |x| ≤ (r−1)T, g ∈ Σ(r−1))`. Stepwise, I set

    I_{r} = (δ^x_{g}P : |x| ≤ T_1+⋯+T_{r−1},  g ∈ Σ_1+⋯+Σ_{r−1}).

Here `𝔊 = 0`, because `G` is dense in `(P¹)^{N+1}`.

Prop 4.3 says `δ^k_g δ^{k'}_{g'} I` and `δ^{k+k'}_{g+g'} I` have the same components meeting `G`.
A multi-index of order `≤ T_1+⋯+T_r` splits into one of order `≤ T_r` and one of order
`≤ T_1+⋯+T_{r−1}`. So, up to components not meeting `G`,

    I_{r+1} = (δ^{T_r}_g I_r : g ∈ Σ_r).                                        (*)

The step-`r` data `(Σ_r, T_r)` enter **only** through (*).

**(b) The chain stops, with a bounded index.** Put `Z_r = G ∩ Z(I_r)` and `d_r = dim Z_r`.
* By the hypothesis, every generator of `I_{n+1}` vanishes at `0 ∈ Σ_1+⋯+Σ_n`. So `Z_{n+1} ∋ 0`
  and `d_{n+1} ≥ 0`.
* `d_0 = n` and `d_1 = n − 1`, since `P ≠ 0` on the irreducible `G`.
* So `n−1 = d_1 ≥ d_2 ≥ ⋯ ≥ d_{n+1} ≥ 0`. There are `n+1` values in `[0, n−1]`, so a first `r ≥ 1`
  with `d_r = d_{r+1}` exists.
* Before `r` the values drop strictly, so **`d_r ≤ n − r`**.

**(c) Philippon's Lemma 5.1 at step r.**
* Some irreducible `V` of dimension `d_r` is a component of both `Z_r` and `Z_{r+1}`. (A component
  of `Z_{r+1}` of dimension `d_r` lies in a component of `Z_r` of dimension `≤ d_r`.)
* By (*) and Prop 4.4, `g + V ⊂ Z(δ^{T_r} I_r)` for every `g ∈ Σ_r`, so `Σ_r ⊂ H_V(T_r)`. This is
  where `Σ_r` and `T_r` enter.
* `H_V(0)` is a finite union of cosets of the stabiliser `G_V`, and `0 ∈ Σ_r` gives
  `G_V ⊂ H_V(T_r)`.
* Take `J' = (δ^x_{g+v}P : |x| ≤ T_1+⋯+T_{r−1}, g ∈ Σ_1+⋯+Σ_{r−1}, v ∈ V)`. Its generators have
  multidegree `D`, whatever the step sizes. Its `G`-part is `H_V(0)`.
* Prop 4.7 (Wüstholz), applied with `T = T_r`, shows that `J'` defines each `σ + G_V^0`,
  `σ ∈ S + S_0`, with length `≥ C(T_r+s, s)`, where `s = codim_A(A ∩ G_V^0)`.
* Prop 3.3 (refined Bezout, with `I₀ = 0` perfect at the points of `G`), Lemma 4.5
  (translation) and `#S ≥ #((Σ_r+G_V)/G_V)` then give the displayed inequality with
  `(Σ_r, T_r)` and `G' = G_V^0`.

**(d) The index is at most the codimension.** `G_V + v ⊂ V` for `v ∈ V`, so
`dim G' ≤ dim V = d_r ≤ n − r`. Hence **`j := r ≤ codim G'`** and `G' ≠ G`.

**(e) Monotone sequences.** With nonincreasing `(Sq m, Tq m)` (step `j` = index `m = j−1`), the
inequality at `j ≤ k` implies it at `m = k−1`. This is exactly Wüstholz's indexing in LNM 1290
Thm 1.1 (codimension `m+1` goes with `(𝒮_m, 𝒯_m)`).

**Verdict.** Every use of `(Σ, T)` in §5 is local to the step at which the chain stabilises, and the
rest of the argument is untouched. **P86* is verified**, conditional only on Philippon's §3–4 (a
published paper, widely used). One caveat: I worked from Numdam's text extraction, with some OCR
noise in the formulas.

The safest fallback is Philippon 2.1 exactly as stated (Σ(n), order nT). That version is **not**
enough for BW; see §4.

---

## 2. Block A: multigraded Hilbert functions and Bezout, without Cohen–Macaulay theory

### 2.1 Pinned Mathlib inventory (5ed2965256, grep scoped to `…/Mathlib`)

| need | status |
|---|---|
| Lasker–Noether | ✓ `RingTheory/Lasker.lean`: `IsLasker`, `IsMinimalPrimaryDecomposition`, `isLasker` |
| associated primes | ✓ `Ideal/AssociatedPrime/*`: `associatedPrimes.finite`, prime filtrations `IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime` |
| minimal primes finite | ✓ `Ideal.finite_minimalPrimes_of_isNoetherianRing` |
| gradings | ✓ `MvPolynomial.weightedHomogeneousSubmodule` / `weightedHomogeneousComponent` with any `AddCommMonoid` weights; ✓ `GradedAlgebra/Homogeneous/Ideal` (prime criteria need a linearly ordered index; use `Lex (Fin (N+1) →₀ ℕ)`) |
| Hilbert polynomial | ◐ `RingTheory/Polynomial/HilbertPoly.lean` has only the power-series side (`hilbertPoly p d`); **no Hilbert–Serre**, no graded modules |
| Krull dimension | ✓ `ringKrullDim`, `Ideal.height`, `KrullsHeightTheorem.lean` (`height_le_spanRank_toENat`) |
| regular sequences | ✓ `Regular/RegularSequence.lean` (`RingTheory.Sequence.IsRegular`, permutation lemmas) |
| depth | ◐ only `Depth/Rees.lean`: `ModuleCat.exists_isRegular_tfae` (Ext characterisation) |
| regular local rings | ◐ `RegularLocalRing/Defs.lean`, `Polynomial.lean` (definitions only) |
| Cohen–Macaulay | ✗ (no `CohenMacaulay` anywhere) |
| multigraded Hilbert polynomial, multiprojective Bezout | ✗ |
| Nullstellensatz, `Module.length`, `NoetherNormalization` | ✓ |

### 2.2 Two design decisions

**(i) Single-graded via the ray `tD`.** Philippon only ever evaluates `H(·; d)` at `d = D`, and all
polynomials have multidegree exactly `D`. So define
`H(I; D) := (dim)! · lc(t ↦ dim(R/I)_{tD})` (`rayDeg`), the Hilbert polynomial of the
Segre–Veronese section `⊕_t R_{tD}`. That ring is standard graded and generated by `R_D`. Hence:
* only the **single-graded** Hilbert–Serre theorem is needed (A2);
* Philippon 3.1 becomes the exact sequence `0 → (R/I)_{(t−1)D} →·P (R/I)_{tD} → (R/(I,P))_{tD} → 0`
  (A3a);
* `H(G; D) = (N+1)!∏D_i` is `∏(tD_i+1)` (A3c);
* translation invariance (4.5) is trivial, since translations are graded automorphisms;
* subgroup degrees (B4) come from an explicit character count, with no intersection theory.

**(ii) Cohen–Macaulay is replaced by one local fact.**
* **Where CM is used.** CM enters Philippon only in Prop 3.3's second inequality, via Fact E: `J_b`
  has no embedded component through a point of `G`.
* **It is genuinely needed.** Philippon's Remark after 3.3 gives a counterexample without it.
  Also, embedded primes of dimension `δ` in the last complete intersection sit inside `Z(J')` and
  cannot be avoided by a generic combination: I checked this against the
  `(K:Q)/K` term of the exact sequence.
* **Only one fact is needed.** Here `I₀ = 0`, and by construction `J_b` is, locally at each
  `𝔪 ∈ 𝒰_b`, generated by a regular sequence. So it suffices to know:

  > Macaulay unmixedness in `ℂ[σ]_𝔪`: associated primes of `A/(f)`, for `f` regular, are minimal
  > over `(f)`.

  That follows from:
  * A5a: Matsumura 17.2 in "regular sequence" form, fully elementary (Nakayama plus one
    associated-prime step; no depth invariance);
  * A5b: depth drops by one modulo a regular element, from Mathlib's Rees theorem plus the
    `Ext` long exact sequence;
  * A5c: `ℂ[σ]_𝔪` has a regular sequence of length `|σ|` and dimension `≤ |σ|`, by Krull.

  **No general CM theory, no "regular ⇒ CM", no dimension formula.**
* **Alternatives I rejected.**
  * Chardin- or Nesterenko-style Bezout bounds need Koszul, linkage or Chow-form machinery. They are
    heavier, not lighter.
  * A "top-dimensional part via Lasker" shortcut fails at exactly the last step. The `(K:Q)/K`
    term has dimension `δ` and enters with the wrong sign.
  * Quotienting by `G'` before Bezout turns the problem into BKK mixed volumes, which is worse.

### 2.3 Block A nodes (statements in the `.lean` files)

| node | content | k lines |
|---|---|---|
| `multiHom_assPrime` (A1) | associated primes of `R/I` multihomogeneous | 1.5–3 |
| `rayHilb_poly` (A2) | eventual polynomiality of `t ↦ dim(R/I)_{tD}`, degree `≤ N+1` (Segre–Veronese reduction plus single-graded Hilbert–Serre for f.g. graded modules over `ℂ[z]`) | 4–7 |
| `rayDeg_hyperplane` (A3a) | cut by a non-zerodivisor `P ∈ R_D`: dim −1, `H` unchanged | 1–2 |
| `rayDeg_additive` (A3b) | `H(I) = ∑_{top minimal p} length((R/I)_p)·H(p)` (graded prime filtration) | 3–5 |
| `rayDeg_bot` (A3c) | `H(G;D) = (N+1)!∏D` | 0.5–1 |
| `rayDeg_mono` (A3d) | `I ≤ J`, same dim ⇒ `H(J) ≤ H(I)` | 0.3–0.6 |
| `rayDim_lt_of_lt` (A3e) | strict dimension drop along relevant primes | 1–2 |
| `refined_bezout` (A4) | Philippon 3.3 (second inequality), `I₀ = 0`, `𝒰` = cone points over `G` | 6–10 |
| `regSeq_le_dim_of_ass` (A5a) | regular-sequence length `≤ dim A/p` for `p ∈ Ass` | 1.5–2.5 |
| `regSeq_quotient` (A5b) | `A/(f)` keeps a regular sequence of length `n − \|f\|` | 1.5–3 |
| `mvpoly_local_regSeq` (A5c) | full-length regular sequence in `ℂ[σ]_𝔪`, `dim ≤ \|σ\|` | 1–2 |
| `unmixed_regSeq` (A5d) | Macaulay unmixedness in `ℂ[σ]_𝔪` | 1–2 |
| **block A total** | | **22–40k** |

**Order.**
1. **Wave 1, parallel:** A1, A2, A5a, A5b, A5c.
2. **Then:** A3a–e, which need A2, and A5d, which needs A5a–c.
3. **Then:** A4, which needs A1, A3a/b/e, A5d and Lasker.

The critical path is A2 → A3 → A4, about 12–20k.

---

## 3. Blocks B and C, and the restated nodes

| node | content | k lines | deps |
|---|---|---|---|
| `subgroup_rayDeg` (B4) | closure of `G_a^ε × ker 𝒵`: `dim = N+1−k`; `H ≥ (N+1−k)!·\|Δ_J\|·D₀^ε·∏_{i∉J}D_{i+1}` (count box classes in `ℤ^N/𝒵`; characters independent) | 2–4 | A2 |
| `zero_estimate_stepwise` (B5 = P86*) | §1.1 with explicit subgroup and degree; internally: B1 operators `δ^x_g` (Philippon 4.1–4.4), B2 connected subgroups are `G_a^ε × ker𝒵`, 𝒵 saturated (binomial ideals via character independence), B3 Wüstholz's length bound (4.6–4.7), Lemma 5.1 assembly | 9–16 | A1–A4, B4 |
| `prim_basis_from_minors` (C1) | for the `J` maximising `\|Δ_J\|∏_J a`, a basis with `∏ℛ ≤ 2^{1−ρ}(ρ!)²r^ρ\|Δ_J\|∏_J a` (Cramer gives `∑a\|x\| ≤ r∑_J a\|x\|`; then `minkowski_basis` on the `J`-projection) | 1–2 | `minkowski_basis` (dispatched) |
| `split_conditions` | the half split fits the budgets and satisfies (E0)–(E3) | 2–4 | — |
| `rank_drop_numerics` | (30) for both cases | 1.5–3 | — |
| `multiplicity_prop` (restated) | assembly, below | 3–6 | B5, C1 |
| `group_reduction` (same signature) | BW §21 with the half split | 2–4 | `multiplicity_prop`, numerics |

**Totals.**
* Blocks B and C, including `group_reduction`: **20.5–39k**.
* **The whole replacement of `multiplicity_prop` and `group_reduction`: ≈43–79k, central ≈58k.** This
  is higher than the scoping estimate of 35–65k, because the numerics and assembly are now counted
  as separate nodes.

**`multiplicity_prop` (restated).** The file carries the exact statement.
* **Hypotheses:**
  * the budgets are sums: `∑_{m≤r} Sq m ≤ 𝒮` and `∑ Tq m ≤ 𝒯`, as on BW p. 32; the dispatched draft
    had dropped this;
  * `1 ≤ 𝒟₀`;
  * (E0) `(r+1)𝒟_j < Tq 0 + 1`, which excludes point collisions for `G_a × ker χ`;
  * (E1) for `m < r` and `|e| = m+1`: `(r+1)!/(r−m)!·𝒟^e < (Sq m+1)·C(Tq m+m+1, m+1)`. This
    excludes transversal subgroups (`ℓ = k`). The factor `(r+1)!/(r−m)!` is Philippon's
    normalisation;
  * (E2) `(r+1)!∏𝒟 < (Sq r+1)·C(Tq r+r, r)`, which excludes `0 × 1`;
  * (E3) `(r+1)!∏_{i≥1}𝒟_i < (Sq(r−1)+1)·C(Tq(r−1)+r−1, r−1)`, which excludes `G_a × 1`;
  * `B` is **integral**;
  * `‖∑B_iℓ_i‖ < π/𝒮`.
* **Conclusion:** there is `1 ≤ ρ < r` such that for every `a > 0` there are a primitive `M ∋ B`
  (ℚ-span) and a `ρ`-set `J` with
  * **case `G_a × H'`:** `∏ℛ·(Sq(ρ−1)+1)·C(Tq(ρ−1)+ρ−1, ρ−1) ≤ constA·∏_J a_i𝒟_i`, or
  * **case `0 × H'`:** `∏ℛ·(Sq ρ+1)·C(Tq ρ+ρ, ρ) ≤ constB·𝒟₀∏_J a_i𝒟_i`.

  Here `constA = 2^{1−ρ}(ρ!)²r^ρ(r+1)!/(r+1−ρ)!` and `constB = 2^{1−ρ}(ρ!)²r^ρ(r+1)!/(r−ρ)!`.

**Proof plan for `multiplicity_prop`.**
1. **Degree-zero coordinates.** Let `Z = {i ≥ 1 : 𝒟_i < 1}`; then `deg_{Y_i}P = 0` for `i ∈ Z`.
   * Work on `G/T_Z = G_a × G_m^{Z^c}` with `W̄ = π(W)`. This is needed because P86* requires
     `D_i ≥ 1`, and padding with `D_i = 1` would cost up to `2^I/D_i` per coordinate.
   * `ℓ` is unchanged: `dim W − dim(W∩Lie G') = dim W̄ − dim(W̄∩Lie Ḡ')` when `Lie G' ⊇ Lie T_Z`.
   * The conditions for `Ḡ` follow from (E0)–(E1), because `(r'+1)!/(r'−m)! ≤ (r+1)!/(r−m)!`.
   * The quotient's `G_a×1` and `0×1` pull back to legitimate case-A/B outputs with `ρ = r' < r`.
2. **Operators.** `applyDer c t0 t` and the `applyW` family `(e₀, (0,c_m))` span the same operator
   algebra, since the derivations commute.
3. **Apply `zero_estimate_stepwise`** with `D_i = ⌊𝒟_i⌋`, `θ_j = e^{ℓ_j}` and `Σ_m = {0..Sq m}`.
4. **Cases.** For `G' = G_a^ε × ker𝒵`: `ℓ = k−1` iff `B ∈ ℚ𝒵` (then `B^⊥ ⊇ 𝒵^⊥`), and otherwise
   `ℓ = k`.
   * `ℓ = k` is excluded by (E1); with a collision, by (E0).
   * `G_a × 1` is excluded by (E3), and `0 × 1` by (E2).
   * **Collisions** happen only for `ρ = 1`, since `ℓ` is ℚ-independent. If `B ∈ ℚχ`, then
     integral `B = mχ` gives `|sχ(ℓ)| ≤ S|Λ'| < π`, so there is no collision.
5. **Primitive basis.** `prim_basis_from_minors`, with the maximising `J`.

**`group_reduction`: signature unchanged.** It consumes `PolyOut` and `h10`, as dispatched.
* **Data:** `𝒟 = calD`, `𝒮 = calS`, `𝒯 = calT`, **`Sq/Tq = halfSplit`** (`x/2` for step 0, `x/(2r)`
  for later steps), `a = σ`, `ℓ = lamP`, `c_m = derVec b k L (ι m)`.
* **Integral `B`:** clear the denominators of the rational `B` with `b = ∑B_iL_i`. The denominator
  divides a minor of `L`, which is `≤ r!∏(2^v dσ_j)`. `log` of that is `≪ 9·2^r SD`, so (10) still
  gives `hΛ`.
* **Conditions:** `split_conditions`.
* **(30):** `rank_drop_numerics` plus `κ(ρ) = (64nd)^{r−ρ}κ(r)`.

**Recomputed margins** (natural log, `h = 1`, `σ_j ≥ 1/d`; script in the session scratchpad,
`mult/recheck.py`):
* (E1) ≥ 4.8, tightest at `m = 0`, `e = e₀`, `r = 2`, `d = 1`; ≥ 7.7 for large `r`;
* (E0) ≥ 6.5;
* (E2) ≥ 44;
* (E3) ≥ 86;
* (30) case A ≥ 85 and case B ≥ 42.

All margins grow with `r` and `d`, and the checks are `D`-homogeneous and `h`-monotone.

---

## 4. Recheck of the BW §21 finding, and interface impact

**Independent recheck.** I read BW p. 59–60 again and recomputed from `Defs.lean`.
* BW take `𝒮_i = 𝒮/(r+1)` and `𝒯_i = [𝒯/(r+1)]` for all `i`.
* (5) at `m = 0`, `m₀ = 1` reads `𝒮₀(𝒯₀+1) ≥ 𝒟₀ = h(D₀+1)`. Here `𝒮𝒯 = 2ξ·16rdh·11.75rD` and
  `D₀ = ⌊rD/(2log 2rd)⌋`.
* So the ratio is `752ξ·d·r·log(2rd)/(r+1)²`. It drops below 1 at **`r = 7198` (d = 1)**,
  `16707` (d = 2) and `109807` (d = 10). The script's E1 margin changes sign between r = 7197 and
  7199.
* BW only justify `𝒮_m(𝒯_m+1) ≥ 𝒟₀/r`, which covers `m ≥ 1` but not `m = 0`, `m₀ = 1`.
* **Confirmed.**

**Correction to my scoping note.** I had called this condition "necessary". What is necessary is
only `(𝒮+1)(𝒯+1) > 𝒟₀`, which the ratio `752ξ·r·d·log 2rd` satisfies easily. The split-specific
condition is what the estimate's *proof* needs, because its first step sees only `(𝒮₀, 𝒯₀)`. So:
* BW's Proposition cannot be invoked for `r ≥ 7198`;
* BW's final Theorem is not refuted;
* the half split repairs the gap.

`bw/MULTIPLICITY_SCOPING.md` is amended accordingly.

**Which dispatched statements encode the equal split?** None.
* `PolyOut` (Defs) fixes only `𝒮 = 2ξ^{-rI}S`, `𝒯 = ξ^{rI+1}T` and the degree bounds.
* `analytic_core` and `bw_independent` consume or produce `PolyOut` and `BH` only.
* The split lived only in the (undispatched) `group_reduction` doc comment, which is rewritten
  here.

**Interface changes to dispatched nodes: none.**
* `group_reduction` keeps its signature; `analytic_core`, `bw_independent` and `PolyOut` are
  untouched.
* What is new:
  * the definitions file `DefsMult.lean`;
  * the changed `multiplicity_prop` statement (not previously dispatched);
  * `group_reduction`'s proof imports `minkowski_basis` indirectly, through
    `prim_basis_from_minors`.
-/

namespace Work.BW

/-- The ray Hilbert function of the closure of `G' = G_a^ε × ker 𝒵` along `tD`: `(tD₀+1)^ε`
times the number of classes of the box `∏ᵢ[0, t·D_{i+1}]` modulo `𝒵`. -/
lemma rayHilb_subIdeal_count (N ρ : ℕ) (D : Fin (N + 1) →₀ ℕ) (t : ℕ) (ε : Bool)
    (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) :
    rayHilb N D (subIdeal N ρ ε M) t =
      (if ε then t * D 0 + 1 else 1) * boxClassCount N ρ M (fun i => t * D i.succ) := by
  cases ε with
  | false =>
      show Module.finrank ℂ (homPiece N (t • D) ⧸ Submodule.comap (homPiece N (t • D)).subtype
        ((subIdeal N ρ false M).restrictScalars ℂ))
        = 1 * boxClassCount N ρ M (fun i => t * D i.succ)
      rw [finrank_subIdeal_false (t • D) M hM]
      simp [Finsupp.smul_apply, smul_eq_mul]
  | true =>
      show Module.finrank ℂ (homPiece N (t • D) ⧸ Submodule.comap (homPiece N (t • D)).subtype
        ((subIdeal N ρ true M).restrictScalars ℂ))
        = (t * D 0 + 1) * boxClassCount N ρ M (fun i => t * D i.succ)
      rw [finrank_subIdeal_true (t • D) M hM]
      simp [Finsupp.smul_apply, smul_eq_mul]

/-- Block B4. The closure of `G' = G_a^ε × ker 𝒵` (rows of `M` a saturated basis of `𝒵`, rank
`ρ`) has dimension `N + 1 − k`, `k = [ε = false] + ρ`, and for every `ρ`-set `J` of torus
columns `H(G'; D) ≥ (N+1−k)! · |Δ_J| · D₀^ε · ∏_{i ∉ J} D_{i+1}`. Route: the ray Hilbert function
of `G'` counts restrictions of monomials, i.e. `(tD₀+1)^ε` times the number of classes of the box
`∏[0, tDᵢ]` in `ℤ^N/𝒵` (characters are linearly independent); the `|Δ_J|` translates of the
`Jᶜ`-sub-box are pairwise inequivalent. -/
theorem subgroup_rayDeg {N ρ : ℕ} (D : Fin (N + 1) →₀ ℕ) (hD : ∀ i, 1 ≤ D i) (ε : Bool)
    (M : Fin ρ → Fin N → ℤ) (hM : PrimSys M) (hρ : ρ ≤ N) :
    rayPoly N D (subIdeal N ρ ε M) ≠ 0 ∧
      rayDim N D (subIdeal N ρ ε M) + ((if ε then 0 else 1) + ρ) = N + 1 ∧
      ∀ (J : Finset (Fin N)) (hJ : J.card = ρ),
        ((N + 1 - ((if ε then 0 else 1) + ρ)).factorial : ℚ) * |(minorJ M J hJ : ℚ)| *
            (if ε then (D 0 : ℚ) else 1) * ∏ i ∈ Jᶜ, (D i.succ : ℚ) ≤
          rayDeg N D (subIdeal N ρ ε M) := by
  classical
  obtain ⟨q, hq⟩ := hsc_isRayPoly_of_multiHom D hD (subIdeal N ρ ε M) (multiHom_subIdeal N ρ ε M)
  have hrayPoly : rayPoly N D (subIdeal N ρ ε M) = q := rayPoly_eq hq
  have hcount : ∀ t : ℕ, rayHilb N D (subIdeal N ρ ε M) t =
      (if ε then t * D 0 + 1 else 1) * boxClassCount N ρ M (fun i => t * D i.succ) :=
    fun t => rayHilb_subIdeal_count N ρ D t ε M hM
  -- the ray Hilbert function never vanishes
  have hray_pos : ∀ t : ℕ, 1 ≤ rayHilb N D (subIdeal N ρ ε M) t := by
    intro t
    rw [hcount t]
    cases ε with
    | false => simpa using one_le_boxClassCount M (fun i => t * D i.succ)
    | true =>
        have h1 : 1 ≤ t * D 0 + 1 := Nat.succ_le_succ (Nat.zero_le _)
        have h2 : 1 ≤ boxClassCount N ρ M (fun i => t * D i.succ) := one_le_boxClassCount M _
        simpa using Nat.mul_le_mul h1 h2
  -- hence the ray Hilbert polynomial is nonzero
  have hq_ne : q ≠ 0 := by
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hq
    intro h0
    have h1 := hT₀ T₀ le_rfl
    rw [h0, Polynomial.eval_zero] at h1
    have h2 : (1 : ℚ) ≤ ((rayHilb N D (subIdeal N ρ ε M) T₀ : ℕ) : ℚ) := by
      exact_mod_cast hray_pos T₀
    linarith
  -- a non-singular maximal minor
  obtain ⟨J₀, hJ₀, hΔ₀⟩ := minorJ_exists_ne_zero M hM.1
  have hD1 : ∀ i : Fin N, (0 : ℚ) < (D i.succ : ℚ) := by
    intro i
    have h := hD i.succ
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h : (0 : ℕ) < D i.succ)
  have hD0 : (0 : ℚ) < (D 0 : ℚ) := by
    have h := hD 0
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h : (0 : ℕ) < D 0)
  have hcJ₀ : (0 : ℚ) < |(minorJ M J₀ hJ₀ : ℚ)| * (if ε then (D 0 : ℚ) else 1) *
      ∏ i ∈ J₀ᶜ, (D i.succ : ℚ) := by
    have h1 : 0 < |(minorJ M J₀ hJ₀ : ℚ)| :=
      abs_pos.mpr (by exact_mod_cast hΔ₀)
    have h2 : 0 < (if ε then (D 0 : ℚ) else 1) := by
      cases ε with
      | false => norm_num
      | true => simpa using hD0
    have h3 : 0 < ∏ i ∈ J₀ᶜ, (D i.succ : ℚ) := Finset.prod_pos (fun i _ => hD1 i)
    exact mul_pos (mul_pos h1 h2) h3
  obtain ⟨C₁, hup⟩ := rayPoly_eval_upper D hD ε M hM hcount hq
  obtain ⟨T₁, hlow⟩ := rayPoly_eval_lower D hD ε M hM hcount hq J₀ hJ₀ hΔ₀
  -- degree and leading coefficient of the ray Hilbert polynomial
  have hdeg : q.natDegree = N + 1 - ((if ε then 0 else 1) + ρ) :=
    natDegree_eq_of_bounds hcJ₀ ⟨C₁, hup⟩ ⟨T₁, hlow⟩
  have hlc_pos : (0 : ℚ) < q.leadingCoeff :=
    lt_of_lt_of_le hcJ₀ (leadingCoeff_lower_of_eventually_lower hdeg ⟨T₁, hlow⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [hrayPoly]
    exact hq_ne
  · rw [rayDim, hrayPoly, hdeg]
    have hk : ((if ε then 0 else 1) + ρ) ≤ 1 + ρ := by
      cases ε <;> simp
    have hk2 : (1 : ℕ) + ρ ≤ N + 1 := by omega
    omega
  · intro J hJ
    have hkey : |(minorJ M J hJ : ℚ)| * (if ε then (D 0 : ℚ) else 1) *
        ∏ i ∈ Jᶜ, (D i.succ : ℚ) ≤ q.leadingCoeff := by
      by_cases hΔ : minorJ M J hJ = 0
      · rw [hΔ]
        simp only [Int.cast_zero, abs_zero, zero_mul]
        exact le_of_lt hlc_pos
      · obtain ⟨T₂, hlow₂⟩ := rayPoly_eval_lower D hD ε M hM hcount hq J hJ hΔ
        exact leadingCoeff_lower_of_eventually_lower hdeg ⟨T₂, hlow₂⟩
    rw [rayDeg, hrayPoly, hdeg]
    have hfac : (0 : ℚ) ≤ ((N + 1 - ((if ε then 0 else 1) + ρ)).factorial : ℚ) := by
      positivity
    calc ((N + 1 - ((if ε then 0 else 1) + ρ)).factorial : ℚ) * |(minorJ M J hJ : ℚ)| *
            (if ε then (D 0 : ℚ) else 1) * ∏ i ∈ Jᶜ, (D i.succ : ℚ)
        = ((N + 1 - ((if ε then 0 else 1) + ρ)).factorial : ℚ) *
            (|(minorJ M J hJ : ℚ)| * (if ε then (D 0 : ℚ) else 1) *
              ∏ i ∈ Jᶜ, (D i.succ : ℚ)) := by ring
      _ ≤ ((N + 1 - ((if ε then 0 else 1) + ρ)).factorial : ℚ) * q.leadingCoeff :=
            mul_le_mul_of_nonneg_left hkey hfac

end Work.BW

end

/- SOURCE: Submission.Work.BW.zero_estimate_stepwise -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive, multiplicity block). Your node is `zero_estimate_stepwise`. The design is below: find your node in the §2.3 or §3 tables for its content, its dependencies and its size.
Definitions: Submission.Work.BW.Defs and Submission.Work.BW.DefsMult (namespace Work.BW).
All 19 nodes of this block are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement in place. The earlier-dispatched nodes (minkowski_basis, etc.) are also live.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name.
Mathlib (pinned) HAS: Lasker (RingTheory/Lasker.lean), associated primes, Krull height, regular sequences (RingTheory/Regular/RegularSequence.lean), the Rees depth theorem (RingTheory/Regular/Depth.lean), graded homogeneous ideals, MvPolynomial weighted homogeneity, and Polynomial.hilbertPoly. It does NOT have Cohen–Macaulay theory, Hilbert–Serre, or multigraded Hilbert polynomials.
Do not weaken numeric constants. If you believe the statement is false, give a concrete counterexample.

===== DESIGN_MULT.md =====
# BW multiplicity block: design (phase 2, 2026-09-27)

This replaces `multiplicity_prop` (BW §10) and `group_reduction` (BW §21) of `bw/DESIGN.md` with a
route through Philippon's zero estimate. The route is P86*, a stepwise form, verified in §1 below.
No other team's Lean was read.

**Sources.**
* Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. SMF 114 (1986)
  355–383. Read in full from the Numdam text (§2–§5).
* BW §10 and §20–21, from the GDZ scan.

**Files in this directory.**
* `DefsMult.lean`: definitions, no `sorry`. Install it as `Submission/Work/BW/DefsMult.lean`,
  importing `Submission.Work.BW.Defs`, in `namespace Work.BW`.
* 19 node statement files. Each ends in `:= by sorry` and has no import or namespace lines.

**Elaboration check.** On 3.144 I built one scratch file: `import Mathlib`,
`import Submission.Work.BW.Defs`, `namespace Work.BW`, then `DefsMult` and all 19 statements. I ran

the workspace. Result: **19 `sorry` warnings, no errors** (Mathlib 5ed2965256). The workspace was
not touched.

---

## 1. P86*: verified

### 1.1 The statement

Take `G = G_a × G_m^N ⊂ (P¹)^{N+1}` and `n = N+1`. Let `A` be the analytic subgroup with Lie
algebra `W`, and let `Σ_1, …, Σ_n` be finite sets, each containing `0`.

**Hypothesis.** `P ≠ 0` has multidegree `D`, and `ord_A P ≥ T_1+⋯+T_n+1` at every point of
`Σ_1+⋯+Σ_n`.

**Conclusion.** There are a connected algebraic subgroup `G' ≠ G` and an index `j ≤ codim G'` with

    C(T_j + ℓ, ℓ) · #((Σ_j + G')/G') · H(G'; D) ≤ H(G; D),     ℓ = dim W − dim(W ∩ Lie G').

This is node `zero_estimate_stepwise`. There it is combined with `subgroup_rayDeg`, which gives
`G' = G_a^ε × ker 𝒵` and bounds `H(G'; D)` below by minors.

### 1.2 Philippon's proof (§5), with the stepwise data marked

The embedding constants are `c_i = 1` here. Def. 4.1 needs formulas of degree `c_i` for
`(h, z) ↦ h + g + Φ(z)`. On each `P¹` factor these are linear:
* `G_a`: `(x₀:x₁) ↦ (x₀ : x₁ + (g+z)x₀)`;
* `G_m`: `(x₀:x₁) ↦ (x₀ : e^{g+z}x₁)`.

A single chart covers `G`. So every `δ^x_{g}P` again has multidegree exactly `D`, and translations
are graded automorphisms of `R`.

**(a) The chain of ideals.** Philippon sets `I_1 = (𝔊, P)` and
`I_r = (𝔊, δ^x_{g}P : |x| ≤ (r−1)T, g ∈ Σ(r−1))`. Stepwise, I set

    I_{r} = (δ^x_{g}P : |x| ≤ T_1+⋯+T_{r−1},  g ∈ Σ_1+⋯+Σ_{r−1}).

Here `𝔊 = 0`, because `G` is dense in `(P¹)^{N+1}`.

Prop 4.3 says `δ^k_g δ^{k'}_{g'} I` and `δ^{k+k'}_{g+g'} I` have the same components meeting `G`.
A multi-index of order `≤ T_1+⋯+T_r` splits into one of order `≤ T_r` and one of order
`≤ T_1+⋯+T_{r−1}`. So, up to components not meeting `G`,

    I_{r+1} = (δ^{T_r}_g I_r : g ∈ Σ_r).                                        (*)

The step-`r` data `(Σ_r, T_r)` enter **only** through (*).

**(b) The chain stops, with a bounded index.** Put `Z_r = G ∩ Z(I_r)` and `d_r = dim Z_r`.
* By the hypothesis, every generator of `I_{n+1}` vanishes at `0 ∈ Σ_1+⋯+Σ_n`. So `Z_{n+1} ∋ 0`
  and `d_{n+1} ≥ 0`.
* `d_0 = n` and `d_1 = n − 1`, since `P ≠ 0` on the irreducible `G`.
* So `n−1 = d_1 ≥ d_2 ≥ ⋯ ≥ d_{n+1} ≥ 0`. There are `n+1` values in `[0, n−1]`, so a first `r ≥ 1`
  with `d_r = d_{r+1}` exists.
* Before `r` the values drop strictly, so **`d_r ≤ n − r`**.

**(c) Philippon's Lemma 5.1 at step r.**
* Some irreducible `V` of dimension `d_r` is a component of both `Z_r` and `Z_{r+1}`. (A component
  of `Z_{r+1}` of dimension `d_r` lies in a component of `Z_r` of dimension `≤ d_r`.)
* By (*) and Prop 4.4, `g + V ⊂ Z(δ^{T_r} I_r)` for every `g ∈ Σ_r`, so `Σ_r ⊂ H_V(T_r)`. This is
  where `Σ_r` and `T_r` enter.
* `H_V(0)` is a finite union of cosets of the stabiliser `G_V`, and `0 ∈ Σ_r` gives
  `G_V ⊂ H_V(T_r)`.
* Take `J' = (δ^x_{g+v}P : |x| ≤ T_1+⋯+T_{r−1}, g ∈ Σ_1+⋯+Σ_{r−1}, v ∈ V)`. Its generators have
  multidegree `D`, whatever the step sizes. Its `G`-part is `H_V(0)`.
* Prop 4.7 (Wüstholz), applied with `T = T_r`, shows that `J'` defines each `σ + G_V^0`,
  `σ ∈ S + S_0`, with length `≥ C(T_r+s, s)`, where `s = codim_A(A ∩ G_V^0)`.
* Prop 3.3 (refined Bezout, with `I₀ = 0` perfect at the points of `G`), Lemma 4.5
  (translation) and `#S ≥ #((Σ_r+G_V)/G_V)` then give the displayed inequality with
  `(Σ_r, T_r)` and `G' = G_V^0`.

**(d) The index is at most the codimension.** `G_V + v ⊂ V` for `v ∈ V`, so
`dim G' ≤ dim V = d_r ≤ n − r`. Hence **`j := r ≤ codim G'`** and `G' ≠ G`.

**(e) Monotone sequences.** With nonincreasing `(Sq m, Tq m)` (step `j` = index `m = j−1`), the
inequality at `j ≤ k` implies it at `m = k−1`. This is exactly Wüstholz's indexing in LNM 1290
Thm 1.1 (codimension `m+1` goes with `(𝒮_m, 𝒯_m)`).

**Verdict.** Every use of `(Σ, T)` in §5 is local to the step at which the chain stabilises, and the
rest of the argument is untouched. **P86* is verified**, conditional only on Philippon's §3–4 (a
published paper, widely used). One caveat: I worked from Numdam's text extraction, with some OCR
noise in the formulas.

The safest fallback is Philippon 2.1 exactly as stated (Σ(n), order nT). That version is **not**
enough for BW; see §4.

---

## 2. Block A: multigraded Hilbert functions and Bezout, without Cohen–Macaulay theory

### 2.1 Pinned Mathlib inventory (5ed2965256, grep scoped to `…/Mathlib`)

| need | status |
|---|---|
| Lasker–Noether | ✓ `RingTheory/Lasker.lean`: `IsLasker`, `IsMinimalPrimaryDecomposition`, `isLasker` |
| associated primes | ✓ `Ideal/AssociatedPrime/*`: `associatedPrimes.finite`, prime filtrations `IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime` |
| minimal primes finite | ✓ `Ideal.finite_minimalPrimes_of_isNoetherianRing` |
| gradings | ✓ `MvPolynomial.weightedHomogeneousSubmodule` / `weightedHomogeneousComponent` with any `AddCommMonoid` weights; ✓ `GradedAlgebra/Homogeneous/Ideal` (prime criteria need a linearly ordered index; use `Lex (Fin (N+1) →₀ ℕ)`) |
| Hilbert polynomial | ◐ `RingTheory/Polynomial/HilbertPoly.lean` has only the power-series side (`hilbertPoly p d`); **no Hilbert–Serre**, no graded modules |
| Krull dimension | ✓ `ringKrullDim`, `Ideal.height`, `KrullsHeightTheorem.lean` (`height_le_spanRank_toENat`) |
| regular sequences | ✓ `Regular/RegularSequence.lean` (`RingTheory.Sequence.IsRegular`, permutation lemmas) |
| depth | ◐ only `Depth/Rees.lean`: `ModuleCat.exists_isRegular_tfae` (Ext characterisation) |
| regular local rings | ◐ `RegularLocalRing/Defs.lean`, `Polynomial.lean` (definitions only) |
| Cohen–Macaulay | ✗ (no `CohenMacaulay` anywhere) |
| multigraded Hilbert polynomial, multiprojective Bezout | ✗ |
| Nullstellensatz, `Module.length`, `NoetherNormalization` | ✓ |

### 2.2 Two design decisions

**(i) Single-graded via the ray `tD`.** Philippon only ever evaluates `H(·; d)` at `d = D`, and all
polynomials have multidegree exactly `D`. So define
`H(I; D) := (dim)! · lc(t ↦ dim(R/I)_{tD})` (`rayDeg`), the Hilbert polynomial of the
Segre–Veronese section `⊕_t R_{tD}`. That ring is standard graded and generated by `R_D`. Hence:
* only the **single-graded** Hilbert–Serre theorem is needed (A2);
* Philippon 3.1 becomes the exact sequence `0 → (R/I)_{(t−1)D} →·P (R/I)_{tD} → (R/(I,P))_{tD} → 0`
  (A3a);
* `H(G; D) = (N+1)!∏D_i` is `∏(tD_i+1)` (A3c);
* translation invariance (4.5) is trivial, since translations are graded automorphisms;
* subgroup degrees (B4) come from an explicit character count, with no intersection theory.

**(ii) Cohen–Macaulay is replaced by one local fact.**
* **Where CM is used.** CM enters Philippon only in Prop 3.3's second inequality, via Fact E: `J_b`
  has no embedded component through a point of `G`.
* **It is genuinely needed.** Philippon's Remark after 3.3 gives a counterexample without it.
  Also, embedded primes of dimension `δ` in the last complete intersection sit inside `Z(J')` and
  cannot be avoided by a generic combination: I checked this against the
  `(K:Q)/K` term of the exact sequence.
* **Only one fact is needed.** Here `I₀ = 0`, and by construction `J_b` is, locally at each
  `𝔪 ∈ 𝒰_b`, generated by a regular sequence. So it suffices to know:

  > Macaulay unmixedness in `ℂ[σ]_𝔪`: associated primes of `A/(f)`, for `f` regular, are minimal
  > over `(f)`.

  That follows from:
  * A5a: Matsumura 17.2 in "regular sequence" form, fully elementary (Nakayama plus one
    associated-prime step; no depth invariance);
  * A5b: depth drops by one modulo a regular element, from Mathlib's Rees theorem plus the
    `Ext` long exact sequence;
  * A5c: `ℂ[σ]_𝔪` has a regular sequence of length `|σ|` and dimension `≤ |σ|`, by Krull.

  **No general CM theory, no "regular ⇒ CM", no dimension formula.**
* **Alternatives I rejected.**
  * Chardin- or Nesterenko-style Bezout bounds need Koszul, linkage or Chow-form machinery. They are
    heavier, not lighter.
  * A "top-dimensional part via Lasker" shortcut fails at exactly the last step. The `(K:Q)/K`
    term has dimension `δ` and enters with the wrong sign.
  * Quotienting by `G'` before Bezout turns the problem into BKK mixed volumes, which is worse.

### 2.3 Block A nodes (statements in the `.lean` files)

| node | content | k lines |
|---|---|---|
| `multiHom_assPrime` (A1) | associated primes of `R/I` multihomogeneous | 1.5–3 |
| `rayHilb_poly` (A2) | eventual polynomiality of `t ↦ dim(R/I)_{tD}`, degree `≤ N+1` (Segre–Veronese reduction plus single-graded Hilbert–Serre for f.g. graded modules over `ℂ[z]`) | 4–7 |
| `rayDeg_hyperplane` (A3a) | cut by a non-zerodivisor `P ∈ R_D`: dim −1, `H` unchanged | 1–2 |
| `rayDeg_additive` (A3b) | `H(I) = ∑_{top minimal p} length((R/I)_p)·H(p)` (graded prime filtration) | 3–5 |
| `rayDeg_bot` (A3c) | `H(G;D) = (N+1)!∏D` | 0.5–1 |
| `rayDeg_mono` (A3d) | `I ≤ J`, same dim ⇒ `H(J) ≤ H(I)` | 0.3–0.6 |
| `rayDim_lt_of_lt` (A3e) | strict dimension drop along relevant primes | 1–2 |
| `refined_bezout` (A4) | Philippon 3.3 (second inequality), `I₀ = 0`, `𝒰` = cone points over `G` | 6–10 |
| `regSeq_le_dim_of_ass` (A5a) | regular-sequence length `≤ dim A/p` for `p ∈ Ass` | 1.5–2.5 |
| `regSeq_quotient` (A5b) | `A/(f)` keeps a regular sequence of length `n − \|f\|` | 1.5–3 |
| `mvpoly_local_regSeq` (A5c) | full-length regular sequence in `ℂ[σ]_𝔪`, `dim ≤ \|σ\|` | 1–2 |
| `unmixed_regSeq` (A5d) | Macaulay unmixedness in `ℂ[σ]_𝔪` | 1–2 |
| **block A total** | | **22–40k** |

**Order.**
1. **Wave 1, parallel:** A1, A2, A5a, A5b, A5c.
2. **Then:** A3a–e, which need A2, and A5d, which needs A5a–c.
3. **Then:** A4, which needs A1, A3a/b/e, A5d and Lasker.

The critical path is A2 → A3 → A4, about 12–20k.

---

## 3. Blocks B and C, and the restated nodes

| node | content | k lines | deps |
|---|---|---|---|
| `subgroup_rayDeg` (B4) | closure of `G_a^ε × ker 𝒵`: `dim = N+1−k`; `H ≥ (N+1−k)!·\|Δ_J\|·D₀^ε·∏_{i∉J}D_{i+1}` (count box classes in `ℤ^N/𝒵`; characters independent) | 2–4 | A2 |
| `zero_estimate_stepwise` (B5 = P86*) | §1.1 with explicit subgroup and degree; internally: B1 operators `δ^x_g` (Philippon 4.1–4.4), B2 connected subgroups are `G_a^ε × ker𝒵`, 𝒵 saturated (binomial ideals via character independence), B3 Wüstholz's length bound (4.6–4.7), Lemma 5.1 assembly | 9–16 | A1–A4, B4 |
| `prim_basis_from_minors` (C1) | for the `J` maximising `\|Δ_J\|∏_J a`, a basis with `∏ℛ ≤ 2^{1−ρ}(ρ!)²r^ρ\|Δ_J\|∏_J a` (Cramer gives `∑a\|x\| ≤ r∑_J a\|x\|`; then `minkowski_basis` on the `J`-projection) | 1–2 | `minkowski_basis` (dispatched) |
| `split_conditions` | the half split fits the budgets and satisfies (E0)–(E3) | 2–4 | — |
| `rank_drop_numerics` | (30) for both cases | 1.5–3 | — |
| `multiplicity_prop` (restated) | assembly, below | 3–6 | B5, C1 |
| `group_reduction` (same signature) | BW §21 with the half split | 2–4 | `multiplicity_prop`, numerics |

**Totals.**
* Blocks B and C, including `group_reduction`: **20.5–39k**.
* **The whole replacement of `multiplicity_prop` and `group_reduction`: ≈43–79k, central ≈58k.** This
  is higher than the scoping estimate of 35–65k, because the numerics and assembly are now counted
  as separate nodes.

**`multiplicity_prop` (restated).** The file carries the exact statement.
* **Hypotheses:**
  * the budgets are sums: `∑_{m≤r} Sq m ≤ 𝒮` and `∑ Tq m ≤ 𝒯`, as on BW p. 32; the dispatched draft
    had dropped this;
  * `1 ≤ 𝒟₀`;
  * (E0) `(r+1)𝒟_j < Tq 0 + 1`, which excludes point collisions for `G_a × ker χ`;
  * (E1) for `m < r` and `|e| = m+1`: `(r+1)!/(r−m)!·𝒟^e < (Sq m+1)·C(Tq m+m+1, m+1)`. This
    excludes transversal subgroups (`ℓ = k`). The factor `(r+1)!/(r−m)!` is Philippon's
    normalisation;
  * (E2) `(r+1)!∏𝒟 < (Sq r+1)·C(Tq r+r, r)`, which excludes `0 × 1`;
  * (E3) `(r+1)!∏_{i≥1}𝒟_i < (Sq(r−1)+1)·C(Tq(r−1)+r−1, r−1)`, which excludes `G_a × 1`;
  * `B` is **integral**;
  * `‖∑B_iℓ_i‖ < π/𝒮`.
* **Conclusion:** there is `1 ≤ ρ < r` such that for every `a > 0` there are a primitive `M ∋ B`
  (ℚ-span) and a `ρ`-set `J` with
  * **case `G_a × H'`:** `∏ℛ·(Sq(ρ−1)+1)·C(Tq(ρ−1)+ρ−1, ρ−1) ≤ constA·∏_J a_i𝒟_i`, or
  * **case `0 × H'`:** `∏ℛ·(Sq ρ+1)·C(Tq ρ+ρ, ρ) ≤ constB·𝒟₀∏_J a_i𝒟_i`.

  Here `constA = 2^{1−ρ}(ρ!)²r^ρ(r+1)!/(r+1−ρ)!` and `constB = 2^{1−ρ}(ρ!)²r^ρ(r+1)!/(r−ρ)!`.

**Proof plan for `multiplicity_prop`.**
1. **Degree-zero coordinates.** Let `Z = {i ≥ 1 : 𝒟_i < 1}`; then `deg_{Y_i}P = 0` for `i ∈ Z`.
   * Work on `G/T_Z = G_a × G_m^{Z^c}` with `W̄ = π(W)`. This is needed because P86* requires
     `D_i ≥ 1`, and padding with `D_i = 1` would cost up to `2^I/D_i` per coordinate.
   * `ℓ` is unchanged: `dim W − dim(W∩Lie G') = dim W̄ − dim(W̄∩Lie Ḡ')` when `Lie G' ⊇ Lie T_Z`.
   * The conditions for `Ḡ` follow from (E0)–(E1), because `(r'+1)!/(r'−m)! ≤ (r+1)!/(r−m)!`.
   * The quotient's `G_a×1` and `0×1` pull back to legitimate case-A/B outputs with `ρ = r' < r`.
2. **Operators.** `applyDer c t0 t` and the `applyW` family `(e₀, (0,c_m))` span the same operator
   algebra, since the derivations commute.
3. **Apply `zero_estimate_stepwise`** with `D_i = ⌊𝒟_i⌋`, `θ_j = e^{ℓ_j}` and `Σ_m = {0..Sq m}`.
4. **Cases.** For `G' = G_a^ε × ker𝒵`: `ℓ = k−1` iff `B ∈ ℚ𝒵` (then `B^⊥ ⊇ 𝒵^⊥`), and otherwise
   `ℓ = k`.
   * `ℓ = k` is excluded by (E1); with a collision, by (E0).
   * `G_a × 1` is excluded by (E3), and `0 × 1` by (E2).
   * **Collisions** happen only for `ρ = 1`, since `ℓ` is ℚ-independent. If `B ∈ ℚχ`, then
     integral `B = mχ` gives `|sχ(ℓ)| ≤ S|Λ'| < π`, so there is no collision.
5. **Primitive basis.** `prim_basis_from_minors`, with the maximising `J`.

**`group_reduction`: signature unchanged.** It consumes `PolyOut` and `h10`, as dispatched.
* **Data:** `𝒟 = calD`, `𝒮 = calS`, `𝒯 = calT`, **`Sq/Tq = halfSplit`** (`x/2` for step 0, `x/(2r)`
  for later steps), `a = σ`, `ℓ = lamP`, `c_m = derVec b k L (ι m)`.
* **Integral `B`:** clear the denominators of the rational `B` with `b = ∑B_iL_i`. The denominator
  divides a minor of `L`, which is `≤ r!∏(2^v dσ_j)`. `log` of that is `≪ 9·2^r SD`, so (10) still
  gives `hΛ`.
* **Conditions:** `split_conditions`.
* **(30):** `rank_drop_numerics` plus `κ(ρ) = (64nd)^{r−ρ}κ(r)`.

**Recomputed margins** (natural log, `h = 1`, `σ_j ≥ 1/d`; script in the session scratchpad,
`mult/recheck.py`):
* (E1) ≥ 4.8, tightest at `m = 0`, `e = e₀`, `r = 2`, `d = 1`; ≥ 7.7 for large `r`;
* (E0) ≥ 6.5;
* (E2) ≥ 44;
* (E3) ≥ 86;
* (30) case A ≥ 85 and case B ≥ 42.

All margins grow with `r` and `d`, and the checks are `D`-homogeneous and `h`-monotone.

---

## 4. Recheck of the BW §21 finding, and interface impact

**Independent recheck.** I read BW p. 59–60 again and recomputed from `Defs.lean`.
* BW take `𝒮_i = 𝒮/(r+1)` and `𝒯_i = [𝒯/(r+1)]` for all `i`.
* (5) at `m = 0`, `m₀ = 1` reads `𝒮₀(𝒯₀+1) ≥ 𝒟₀ = h(D₀+1)`. Here `𝒮𝒯 = 2ξ·16rdh·11.75rD` and
  `D₀ = ⌊rD/(2log 2rd)⌋`.
* So the ratio is `752ξ·d·r·log(2rd)/(r+1)²`. It drops below 1 at **`r = 7198` (d = 1)**,
  `16707` (d = 2) and `109807` (d = 10). The script's E1 margin changes sign between r = 7197 and
  7199.
* BW only justify `𝒮_m(𝒯_m+1) ≥ 𝒟₀/r`, which covers `m ≥ 1` but not `m = 0`, `m₀ = 1`.
* **Confirmed.**

**Correction to my scoping note.** I had called this condition "necessary". What is necessary is
only `(𝒮+1)(𝒯+1) > 𝒟₀`, which the ratio `752ξ·r·d·log 2rd` satisfies easily. The split-specific
condition is what the estimate's *proof* needs, because its first step sees only `(𝒮₀, 𝒯₀)`. So:
* BW's Proposition cannot be invoked for `r ≥ 7198`;
* BW's final Theorem is not refuted;
* the half split repairs the gap.

`bw/MULTIPLICITY_SCOPING.md` is amended accordingly.

**Which dispatched statements encode the equal split?** None.
* `PolyOut` (Defs) fixes only `𝒮 = 2ξ^{-rI}S`, `𝒯 = ξ^{rI+1}T` and the degree bounds.
* `analytic_core` and `bw_independent` consume or produce `PolyOut` and `BH` only.
* The split lived only in the (undispatched) `group_reduction` doc comment, which is rewritten
  here.

**Interface changes to dispatched nodes: none.**
* `group_reduction` keeps its signature; `analytic_core`, `bw_independent` and `PolyOut` are
  untouched.
* What is new:
  * the definitions file `DefsMult.lean`;
  * the changed `multiplicity_prop` statement (not previously dispatched);
  * `group_reduction`'s proof imports `minkowski_basis` indirectly, through
    `prim_basis_from_minors`.
-/

namespace Work.BW

/-- Block B5 (P86*: Philippon 1986, 2.1 with a step-dependent point set and order; §5 proof
with `(Σ_j, T_j)` in step `j`). `G = G_a × G_m^N ⊂ (P¹)^{N+1}`, invariant derivations `derC (w k)`,
points `s·γ = (s, θ^s)`. If `P ≠ 0` (partial degrees `≤ D`, all `D_i ≥ 1`) is killed by every
product of `≤ ∑ Tq` derivations at every `s ≤ ∑ Sq`, then some connected `G' = G_a^ε × ker 𝒵 ≠ G`
of codimension `k = [ε = false] + ρ` and some step `m + 1 ≤ k` satisfy, for every `ρ`-set `J`
with `Δ_J ≠ 0`,
`C(Tq m + ℓ, ℓ) · #((Σ_m + G')/G') · (N+1−k)! |Δ_J| D₀^ε ∏_{i∉J} D_{i+1} ≤ (N+1)! ∏ D`,
`ℓ = dim W − dim (W ∩ Lie G')`. Route: B1 translation/derivation operators (Philippon 4.1–4.4,
all `c_i = 1` here), B2 connected subgroups are `G_a^ε × ker 𝒵`, B3 Wüstholz's length bound
(Philippon 4.6–4.7), the §5.1 argument at the first index where the dimensions stop dropping, then
`refined_bezout`, `rayDeg_bot`, `subgroup_rayDeg`. -/
theorem zero_estimate_stepwise {N q : ℕ} (P : MvPolynomial (Fin (N + 1)) ℂ) (hP : P ≠ 0)
    (D : Fin (N + 1) → ℕ) (hD : ∀ i, 1 ≤ D i) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (w : Fin q → Fin (N + 1) → ℂ) (θ : Fin N → ℂ) (hθ : ∀ i, θ i ≠ 0) (Sq Tq : ℕ → ℕ)
    (hvan : ∀ s, s ≤ ∑ m ∈ Finset.range (N + 1), Sq m → ∀ t : Fin q → ℕ,
      ∑ k, t k ≤ ∑ m ∈ Finset.range (N + 1), Tq m →
      MvPolynomial.eval (ptTheta θ s) (applyW w t P) = 0) :
    ∃ (ε : Bool) (ρ : ℕ) (M : Fin ρ → Fin N → ℤ), ρ ≤ N ∧ PrimSys M ∧ ¬ (ε = true ∧ ρ = 0) ∧
      ∃ m : ℕ, m + 1 ≤ (if ε then 0 else 1) + ρ ∧
        ∀ (J : Finset (Fin N)) (hJ : J.card = ρ), minorJ M J hJ ≠ 0 →
          (((Tq m + ellW w ε M).choose (ellW w ε M) : ℕ) : ℝ) * (cardMod ε M θ (Sq m) : ℝ) *
              ((N + 1 - ((if ε then 0 else 1) + ρ)).factorial : ℝ) * |(minorJ M J hJ : ℝ)| *
              (if ε then (D 0 : ℝ) else 1) * ∏ i ∈ Jᶜ, (D i.succ : ℝ) ≤
            ((N + 1).factorial : ℝ) * ∏ i, (D i : ℝ) := by
  classical
  have hfs : ∀ i : Fin (N + 1), (fsD D) i = D i := fun i => rfl
  obtain ⟨r, hr1, -, 𝔓, hprim, hG, hmin, hchain, hmax, hdim⟩ :=
    chain_first_stable P hP D hD hdeg w θ hθ Sq Tq hvan
  have hS : (∑ m ∈ Finset.range (r - 1), Sq m) + Sq (r - 1) = ∑ m ∈ Finset.range r, Sq m := by
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel hr1]
  have hT : (∑ m ∈ Finset.range (r - 1), Tq m) + Tq (r - 1) = ∑ m ∈ Finset.range r, Tq m := by
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel hr1]
  obtain ⟨ε, ρ, M, hρ, hM, hrdim, hineq⟩ :=
    stab_step P hP D hD hdeg w θ hθ (∑ m ∈ Finset.range (r - 1), Sq m)
      (∑ m ∈ Finset.range (r - 1), Tq m) (Sq (r - 1)) (Tq (r - 1)) 𝔓 hprim hG hmin
      (by rw [hS, hT]; exact hchain) hmax
  obtain ⟨-, hraydim, hraydeg⟩ := subgroup_rayDeg (fsD D) (by simpa [fsD] using hD) ε M hM hρ
  have hrk : r ≤ (if ε then 0 else 1) + ρ := by
    have h3 : N + 1 - rayDim N (fsD D) (subIdeal N ρ ε M) = (if ε then 0 else 1) + ρ := by
      omega
    have h2 : N + 1 - rayDim N (fsD D) 𝔓 ≤ N + 1 - rayDim N (fsD D) (subIdeal N ρ ε M) :=
      Nat.sub_le_sub_left hrdim (N + 1)
    have h1 : r ≤ N + 1 - rayDim N (fsD D) 𝔓 := by omega
    omega
  have hkpos : 1 ≤ (if ε then 0 else 1) + ρ := le_trans hr1 hrk
  refine ⟨ε, ρ, M, hρ, hM, ?_, r - 1, ?_, ?_⟩
  · rintro ⟨hε, hρ0⟩
    rw [hε, hρ0] at hkpos
    simp at hkpos
  · rw [Nat.sub_add_cancel hr1]
    exact hrk
  · intro J hJ hJne
    have hq : (((Tq (r - 1) + ellW w ε M).choose (ellW w ε M) : ℕ) : ℚ) *
        (cardMod ε M θ (Sq (r - 1)) : ℚ) *
        ((N + 1 - ((if ε then 0 else 1) + ρ)).factorial : ℚ) * |(minorJ M J hJ : ℚ)| *
        (if ε then (D 0 : ℚ) else 1) * ∏ i ∈ Jᶜ, (D i.succ : ℚ) ≤
        ((N + 1).factorial : ℚ) * ∏ i, (D i : ℚ) := by
      have hA : (0 : ℚ) ≤ (((Tq (r - 1) + ellW w ε M).choose (ellW w ε M) : ℕ) : ℚ) *
          (cardMod ε M θ (Sq (r - 1)) : ℚ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left (hraydeg J hJ) hA
      refine le_trans (le_of_eq ?_) (le_trans h1 hineq)
      simp only [mul_assoc, hfs]
    exact_mod_cast hq

end Work.BW

end

/- SOURCE: Submission.Work.BW.ellW_dichotomy -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The `ellW` dichotomy of `multiplicity_prop`

Let `G = G_a × G_m^N` with `N = r`, let `c : Fin (r-1) → Fin r → ℚ` be `ℚ`-linearly independent,
let `M : Fin ρ → Fin r → ℤ` have `ℚ`-linearly independent rows, and let
`w = (e₀, (0,c_1), …, (0,c_{r-1}))` be the standard operator family (`e₀ = (1,0,…,0)`).
Write `W = span (range w) ⊂ ℂ^{r+1} = Lie G` and let `G' = G_a^ε × ker 𝒵` be the analytic
subgroup cut out by `ε` (`ε = true`: include the `G_a` factor) and by the `ρ` characters with
exponents given by the rows of `M`; `lieSub r ρ ε M = Lie G'`.

This file proves the dichotomy
`ellW w ε M = dim W − dim (W ∩ Lie G') ∈ {k−1, k}` where `k = (if ε then ρ else ρ+1)`:

* `ellW w true M  = (r-1) - d` and `ellW w false M = r - d`, where `d = dim (span c ∩ ker M)`;
* `r - ρ - 1 ≤ d ≤ r - ρ` (dimension formula for `span c` and `ker M` in `ℂ^r`).

Hence `ellW w true M ∈ {ρ-1, ρ}` and `ellW w false M ∈ {ρ, ρ+1}`.
-/

namespace Work.BW

noncomputable section

/-! ## Auxiliary linear algebra -/

/-- The vector `e₀`, a unit vector with a `1` in the first (`G_a`) coordinate. -/
private def bwLocal806_eZero (r : ℕ) : Fin (r + 1) → ℂ := Pi.single (0 : Fin (r + 1)) 1

/-- The tail projection `ℂ^{r+1} → ℂ^r`, `v ↦ (v_1, …, v_r)`. -/
private def bwLocal806_dTail (r : ℕ) : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ) where
  toFun v := fun i => v i.succ
  map_add' x y := by funext i; rfl
  map_smul' a x := by funext i; rfl

/-- `ℂ^r → ℂ^{r+1}`, `u ↦ (0, u)` (zero in the `G_a` coordinate). -/
private def bwLocal806_dCons (r : ℕ) : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ) where
  toFun u := Fin.cons 0 u
  map_add' x y := by funext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' a x := by funext i; refine Fin.cases ?_ ?_ i <;> simp

@[simp] private lemma bwLocal806_dTail_apply {r : ℕ} (v : Fin (r + 1) → ℂ) (i : Fin r) :
    bwLocal806_dTail r v i = v i.succ := rfl

@[simp] private lemma bwLocal806_dTail_cons {r : ℕ} (a : ℂ) (u : Fin r → ℂ) :
    bwLocal806_dTail r (Fin.cons a u) = u := by funext i; simp

@[simp] private lemma bwLocal806_dTail_dCons {r : ℕ} (u : Fin r → ℂ) : bwLocal806_dTail r (bwLocal806_dCons r u) = u := by
  funext i; simp [bwLocal806_dCons]

private lemma bwLocal806_dCons_injective (r : ℕ) : Function.Injective (bwLocal806_dCons r) := by
  intro u v h
  have := congrArg (bwLocal806_dTail r) h
  simpa using this

@[simp] private lemma bwLocal806_dTail_eZero (r : ℕ) : bwLocal806_dTail r (bwLocal806_eZero r) = 0 := by
  funext i
  simp only [bwLocal806_dTail_apply, bwLocal806_eZero, Pi.zero_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]

/-- The matrix of `M` with entries cast to `ℂ`. -/
private def bwLocal806_matC {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ) : Matrix (Fin ρ) (Fin r) ℂ :=
  Matrix.of (fun j i => ((M j i : ℂ)))

/-- `u ↦ M u` on column vectors. -/
private def bwLocal806_mLin {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ) : (Fin r → ℂ) →ₗ[ℂ] (Fin ρ → ℂ) :=
  (bwLocal806_matC M).mulVecLin

private lemma bwLocal806_mLin_apply {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ) (u : Fin r → ℂ) (j : Fin ρ) :
    bwLocal806_mLin M u j = ∑ i, ((M j i : ℂ)) * u i := by
  simp only [bwLocal806_mLin, bwLocal806_matC, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.of_apply]

private lemma bwLocal806_mLin_range_eq_top {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    LinearMap.range (bwLocal806_mLin M) = ⊤ := by
  have hMℂ : LinearIndependent ℂ (bwLocal806_matC M).row := by
    have h := (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℂ)
      (v := fun j : Fin ρ => fun i : Fin r => ((M j i : ℤ) : ℚ))).mpr hM
    have h2 : (bwLocal806_matC M).row = (fun j : Fin ρ => fun i : Fin r => (((M j i : ℤ) : ℚ) : ℂ)) := by
      funext j i
      simp [bwLocal806_matC, Matrix.row]
    rw [h2]
    exact h
  rw [bwLocal806_mLin]
  refine Submodule.eq_top_of_finrank_eq ?_
  change (bwLocal806_matC M).rank = Module.finrank ℂ (Fin ρ → ℂ)
  rw [LinearIndependent.rank_matrix hMℂ, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma bwLocal806_finrank_ker_mLin {r ρ : ℕ} (hρr : ρ ≤ r) (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    Module.finrank ℂ ↥(LinearMap.ker (bwLocal806_mLin M)) = r - ρ := by
  have h := LinearMap.finrank_range_add_finrank_ker (bwLocal806_mLin M)
  rw [bwLocal806_mLin_range_eq_top M hM] at h
  simp only [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- The family `c` with values cast to `ℂ`. -/
private def bwLocal806_csVec {r : ℕ} (c : Fin (r - 1) → Fin r → ℚ) : Fin (r - 1) → (Fin r → ℂ) :=
  fun m i => ((c m i : ℚ) : ℂ)

/-- The `ℂ`-span of the family `c`. -/
private def bwLocal806_spanC {r : ℕ} (c : Fin (r - 1) → Fin r → ℚ) : Submodule ℂ (Fin r → ℂ) :=
  Submodule.span ℂ (Set.range (bwLocal806_csVec c))

/-- `span c`, transported to the tail coordinates of `ℂ^{r+1}`. -/
private def bwLocal806_subU {r : ℕ} (c : Fin (r - 1) → Fin r → ℚ) : Submodule ℂ (Fin (r + 1) → ℂ) :=
  (bwLocal806_spanC c).map (bwLocal806_dCons r)

private lemma bwLocal806_finrank_spanC {r : ℕ} (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c) :
    Module.finrank ℂ ↥(bwLocal806_spanC c) = r - 1 := by
  have hcℂ : LinearIndependent ℂ (bwLocal806_csVec c) := by
    have h := (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℂ) (v := c)).mpr hc
    have h2 : bwLocal806_csVec c = (fun m : Fin (r - 1) => ⇑(algebraMap ℚ ℂ) ∘ c m) := by
      funext m i
      simp [bwLocal806_csVec]
    rw [h2]
    exact h
  rw [bwLocal806_spanC, finrank_span_eq_card hcℂ, Fintype.card_fin]

private lemma bwLocal806_iInf_ker_eq {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ) :
    (⨅ j : Fin ρ, LinearMap.ker
      (∑ i : Fin r, ((M j i : ℂ)) •
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) i.succ))
      = LinearMap.ker ((bwLocal806_mLin M).comp (bwLocal806_dTail r)) := by
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  have h : ∀ j : Fin ρ,
      ((∑ i : Fin r, ((M j i : ℂ)) •
          LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) i.succ) v)
        = (bwLocal806_mLin M) ((bwLocal806_dTail r) v) j := by
    intro j
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      bwLocal806_dTail_apply, bwLocal806_mLin_apply]
  constructor
  · intro hv
    funext j
    rw [← h j]
    exact hv j
  · intro hv j
    rw [h j]
    exact congrFun hv j

private lemma bwLocal806_lieSub_eq_ker {r ρ : ℕ} (M : Fin ρ → Fin r → ℤ) (ε : Bool) :
    lieSub r ρ ε M = (if ε then ⊤ else LinearMap.ker
        (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0)) ⊓
      LinearMap.ker ((bwLocal806_mLin M).comp (bwLocal806_dTail r)) := by
  simp only [lieSub, bwLocal806_iInf_ker_eq M]

/-- Rank–nullity for the restriction of `f` to a submodule: `dim (f '' P) = dim P - dim (P ∩ ker f)`. -/
private theorem bwLocal806_finrank_map_inf_ker {K : Type*} [Field K] {V W : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (P : Submodule K V) :
    Module.finrank K ↥(P.map f) = Module.finrank K ↥P - Module.finrank K ↥(P ⊓ LinearMap.ker f) := by
  have hker : LinearMap.ker (f.comp P.subtype) = Submodule.comap P.subtype (LinearMap.ker f) :=
    LinearMap.ker_comp P.subtype f
  have hfin : Module.finrank K ↥(LinearMap.ker (f.comp P.subtype))
      = Module.finrank K ↥(P ⊓ LinearMap.ker f) := by
    rw [hker, ← Submodule.finrank_map_subtype_eq P
        (Submodule.comap P.subtype (LinearMap.ker f)), Submodule.map_comap_subtype]
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.comp P.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, hfin] at hrn
  omega

/-! ## The dichotomy -/

/-- The `ellW` dichotomy of `multiplicity_prop`: for the standard operator family
`w = (∂₀, D_1, …, D_{r-1})` (i.e. `w 0 = e₀` and `w m.succ = (0, c_m)`) with the `c_m`
`ℚ`-linearly independent, and `M` with `ℚ`-linearly independent rows, the codimension
`ellW w ε M = dim W − dim(W ∩ lieSub)` of the analytic subgroup inside `G' = G_a^ε × ker 𝒵`
takes exactly one of the two values `k − 1` and `k`, where `k = (if ε then 0 else 1) + ρ` is the
codimension of `G'` in `G`. -/
theorem ellW_dichotomy {r ρ : ℕ} (hr : 2 ≤ r) (hρr : ρ ≤ r)
    (c : Fin (r - 1) → Fin r → ℚ) (hc : LinearIndependent ℚ c)
    (M : Fin ρ → Fin r → ℤ) (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ)))
    (ε : Bool) (w : Fin (r - 1 + 1) → Fin (r + 1) → ℂ)
    (hw0 : w 0 = Pi.single (0 : Fin (r + 1)) (1 : ℂ))
    (hw1 : ∀ m : Fin (r - 1), w m.succ = Fin.cons 0 (fun i : Fin r => ((c m i : ℚ) : ℂ))) :
    ellW (N := r) (q := r - 1 + 1) w ε M = (if ε then ρ else ρ + 1) - 1 ∨
    ellW (N := r) (q := r - 1 + 1) w ε M = (if ε then ρ else ρ + 1) := by
  classical
  -- ## Elementary dimensions
  have hfinA : Module.finrank ℂ ↥(bwLocal806_spanC c) = r - 1 := bwLocal806_finrank_spanC c hc
  have hfinK : Module.finrank ℂ ↥(LinearMap.ker (bwLocal806_mLin M)) = r - ρ := bwLocal806_finrank_ker_mLin hρr M hM
  have hfinU : Module.finrank ℂ ↥(bwLocal806_subU c) = r - 1 := by
    have e := Submodule.equivMapOfInjective (bwLocal806_dCons r) (bwLocal806_dCons_injective r) (bwLocal806_spanC c)
    have h : Module.finrank ℂ ↥(bwLocal806_subU c) = Module.finrank ℂ ↥(bwLocal806_spanC c) := by
      rw [bwLocal806_subU]
      exact (LinearEquiv.finrank_eq e).symm
    rw [h, hfinA]
  -- ## The span of the operator family
  have hrange : Set.range w = insert (bwLocal806_eZero r) (bwLocal806_dCons r '' Set.range (bwLocal806_csVec c)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ ?_ i
      · exact Or.inl hw0
      · intro m
        exact Or.inr ⟨bwLocal806_csVec c m, ⟨m, rfl⟩, (hw1 m).symm⟩
    · rintro (hx | ⟨u, ⟨m, rfl⟩, rfl⟩)
      · exact ⟨0, hw0.trans hx.symm⟩
      · exact ⟨m.succ, hw1 m⟩
  have hWU : Submodule.span ℂ (Set.range w) = ℂ ∙ bwLocal806_eZero r ⊔ bwLocal806_subU c := by
    calc Submodule.span ℂ (Set.range w)
        = Submodule.span ℂ (insert (bwLocal806_eZero r) (bwLocal806_dCons r '' Set.range (bwLocal806_csVec c))) := by
            rw [hrange]
      _ = ℂ ∙ bwLocal806_eZero r ⊔ Submodule.span ℂ (bwLocal806_dCons r '' Set.range (bwLocal806_csVec c)) :=
            Submodule.span_insert _ _
      _ = ℂ ∙ bwLocal806_eZero r ⊔ bwLocal806_subU c := by
            rw [← Submodule.map_span (bwLocal806_dCons r) (Set.range (bwLocal806_csVec c)), bwLocal806_subU, bwLocal806_spanC]
  have hsU : ℂ ∙ bwLocal806_eZero r ⊓ bwLocal806_subU c = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxs, hxu⟩ := Submodule.mem_inf.mp hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxs
    rw [bwLocal806_subU, bwLocal806_spanC] at hxu
    obtain ⟨u, -, hu⟩ := Submodule.mem_map.mp hxu
    have hx0 : x 0 = 0 := by rw [← hu]; simp [bwLocal806_dCons]
    have haz : a = 0 := by
      have h := hx0
      rw [← ha] at h
      simpa [bwLocal806_eZero] using h
    rw [← ha, haz, zero_smul]
  have hsne : bwLocal806_eZero r ≠ 0 := by
    intro h
    simpa [bwLocal806_eZero] using congrFun h 0
  have hfinW0 : Module.finrank ℂ ↥(ℂ ∙ bwLocal806_eZero r ⊔ bwLocal806_subU c) = r := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ bwLocal806_eZero r) (bwLocal806_subU c)
    rw [hsU, finrank_bot, add_zero, finrank_span_singleton hsne, hfinU] at h
    omega
  have hfinW : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range w)) = r := by
    rw [hWU, hfinW0]
  -- ## Bounds for the intersection dimension
  have hd_le : Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) ≤ r - ρ :=
    (Submodule.finrank_mono
      (inf_le_right : bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M) ≤ LinearMap.ker (bwLocal806_mLin M))).trans_eq hfinK
  have hd_ge : r - ρ - 1 ≤ Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (bwLocal806_spanC c) (LinearMap.ker (bwLocal806_mLin M))
    have htop : Module.finrank ℂ ↥(bwLocal806_spanC c ⊔ LinearMap.ker (bwLocal806_mLin M)) ≤ r := by
      have hle := Submodule.finrank_mono (le_top : bwLocal806_spanC c ⊔ LinearMap.ker (bwLocal806_mLin M) ≤ ⊤)
      rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    rw [hfinA, hfinK] at h
    omega
  -- ## The image of the span under the character forms
  have hcomp : ((bwLocal806_mLin M).comp (bwLocal806_dTail r)).comp (bwLocal806_dCons r) = bwLocal806_mLin M := by
    ext u
    simp
  have hsubU : (bwLocal806_subU c).map ((bwLocal806_mLin M).comp (bwLocal806_dTail r)) = (bwLocal806_spanC c).map (bwLocal806_mLin M) := by
    rw [bwLocal806_subU, ← Submodule.map_comp (bwLocal806_dCons r) ((bwLocal806_mLin M).comp (bwLocal806_dTail r)) (bwLocal806_spanC c), hcomp]
  have hAsub : (ℂ ∙ bwLocal806_eZero r).map ((bwLocal806_mLin M).comp (bwLocal806_dTail r)) = ⊥ := by
    have h0 : ((bwLocal806_mLin M).comp (bwLocal806_dTail r)) (bwLocal806_eZero r) = 0 := by simp
    rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_eq_bot]
    exact h0
  -- ## The two cases
  cases ε with
  | true =>
    have hlie : lieSub r ρ true M = LinearMap.ker ((bwLocal806_mLin M).comp (bwLocal806_dTail r)) := by
      rw [bwLocal806_lieSub_eq_ker M true]
      simp
    have hA : ellW (N := r) (q := r - 1 + 1) w true M
        = Module.finrank ℂ ↥(Submodule.span ℂ (Set.range w)) -
          Module.finrank ℂ ↥(Submodule.span ℂ (Set.range w) ⊓
            LinearMap.ker ((bwLocal806_mLin M).comp (bwLocal806_dTail r))) := by
      rw [ellW]
      exact congrArg (fun t : ℕ => Module.finrank ℂ ↥(Submodule.span ℂ (Set.range w)) - t)
        (congrArg (fun s : Submodule ℂ (Fin (r + 1) → ℂ) =>
          Module.finrank ℂ ↥(Submodule.span ℂ (Set.range w) ⊓ s)) hlie)
    have hB : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range w)) -
          Module.finrank ℂ ↥(Submodule.span ℂ (Set.range w) ⊓
            LinearMap.ker ((bwLocal806_mLin M).comp (bwLocal806_dTail r))) =
        Module.finrank ℂ ↥((Submodule.span ℂ (Set.range w)).map
          ((bwLocal806_mLin M).comp (bwLocal806_dTail r))) :=
      (bwLocal806_finrank_map_inf_ker ((bwLocal806_mLin M).comp (bwLocal806_dTail r))
        (Submodule.span ℂ (Set.range w))).symm
    have hC : Module.finrank ℂ ↥((Submodule.span ℂ (Set.range w)).map
          ((bwLocal806_mLin M).comp (bwLocal806_dTail r))) = Module.finrank ℂ ↥((bwLocal806_spanC c).map (bwLocal806_mLin M)) := by
      rw [hWU, Submodule.map_sup, hAsub, bot_sup_eq, hsubU]
    have hD : Module.finrank ℂ ↥((bwLocal806_spanC c).map (bwLocal806_mLin M)) =
        (r - 1) - Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) := by
      rw [bwLocal806_finrank_map_inf_ker (bwLocal806_mLin M) (bwLocal806_spanC c), hfinA]
    have hell : ellW (N := r) (q := r - 1 + 1) w true M
        = (r - 1) - Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) :=
      ((hA.trans hB).trans hC).trans hD
    change ellW (N := r) (q := r - 1 + 1) w true M = ρ - 1 ∨
      ellW (N := r) (q := r - 1 + 1) w true M = ρ
    by_cases hd : Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) = r - ρ
    · left
      rw [hell, hd]
      omega
    · right
      have hd' : Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) = r - ρ - 1 := by omega
      rw [hell, hd']
      omega
  | false =>
    have hlie : lieSub r ρ false M = LinearMap.ker
          (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0) ⊓
        LinearMap.ker ((bwLocal806_mLin M).comp (bwLocal806_dTail r)) := by
      rw [bwLocal806_lieSub_eq_ker M false]
      simp
    have hUproj : ∀ x ∈ bwLocal806_subU c, x ∈ LinearMap.ker
        (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0) := by
      intro x hx
      rw [bwLocal806_subU, bwLocal806_spanC] at hx
      obtain ⟨u, -, hu⟩ := Submodule.mem_map.mp hx
      rw [LinearMap.mem_ker, LinearMap.proj_apply, ← hu]
      simp [bwLocal806_dCons]
    have hWker : Submodule.span ℂ (Set.range w) ⊓ LinearMap.ker
        (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) 0) = bwLocal806_subU c := by
      refine le_antisymm ?_ ?_
      · intro x hx
        obtain ⟨hxW, hxK⟩ := Submodule.mem_inf.mp hx
        rw [hWU] at hxW
        obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hxW
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
        have hz0 : z 0 = 0 := by
          have h := hUproj z hz
          rwa [LinearMap.mem_ker, LinearMap.proj_apply] at h
        have hx0 : x 0 = 0 := by
          have h := hxK
          rwa [LinearMap.mem_ker, LinearMap.proj_apply] at h
        have hsplit : x 0 = y 0 + z 0 := by rw [← hyz, Pi.add_apply]
        have hy0 : y 0 = a := by rw [← ha]; simp [bwLocal806_eZero]
        have haz : a = 0 := by
          have h3 : x 0 = a := by simp only [hsplit, hy0, hz0, add_zero]
          rw [h3] at hx0
          exact hx0
        rw [← hyz, ← ha, haz, zero_smul, zero_add]
        exact hz
      · intro x hx
        exact Submodule.mem_inf.mpr
          ⟨by rw [hWU]; exact Submodule.mem_sup_right hx, hUproj x hx⟩
    have hUker : bwLocal806_subU c ⊓ LinearMap.ker ((bwLocal806_mLin M).comp (bwLocal806_dTail r))
        = (bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)).map (bwLocal806_dCons r) := by
      rw [bwLocal806_subU, Submodule.map_inf_eq_map_inf_comap,
        ← LinearMap.ker_comp (bwLocal806_dCons r) ((bwLocal806_mLin M).comp (bwLocal806_dTail r)), hcomp]
    have hfinMap : Module.finrank ℂ ↥((bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)).map (bwLocal806_dCons r))
        = Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (bwLocal806_dCons r) (bwLocal806_dCons_injective r)
        (bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)))).symm
    have hfin : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range w) ⊓ lieSub r ρ false M)
        = Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) := by
      rw [hlie, ← inf_assoc, hWker, hUker, hfinMap]
    have hell : ellW (N := r) (q := r - 1 + 1) w false M
        = r - Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) := by
      rw [ellW, hfin, hfinW]
    change ellW (N := r) (q := r - 1 + 1) w false M = ρ ∨
      ellW (N := r) (q := r - 1 + 1) w false M = ρ + 1
    by_cases hd : Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) = r - ρ
    · left
      rw [hell, hd]
      omega
    · right
      have hd' : Module.finrank ℂ ↥(bwLocal806_spanC c ⊓ LinearMap.ker (bwLocal806_mLin M)) = r - ρ - 1 := by omega
      rw [hell, hd']
      omega

end

end Work.BW

end
