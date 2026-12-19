import FourLegCuts

/-!
# Order in each block

Ordered blocks divide the vertex set `Σ i : I, W i`.
The relation `armUp` holds when two vertices are in the same block and the first vertex is smaller.
A subtour point with tight suffix cuts sends total weight `1` to higher vertices in the same arm
from each non-top vertex.
In the opposite direction, a symmetric matrix with zero diagonal, row sums `2`, and these unit
sums gives tight suffix cuts.
If each entry is half-integral, then each `bundleMass` is half-integral.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Give the strict order relation on vertices in the same arm. -/
def armUp {W : I → Type} [∀ i, LT (W i)] : (Σ i, W i) → (Σ i, W i) → Prop
  | ⟨i, a⟩, ⟨j, b⟩ => ∃ h : i = j, h ▸ a < b

omit [Fintype I] in
instance instDecidableRelArmUp {W : I → Type} [∀ i, LT (W i)]
    [∀ i, DecidableRel (α := W i) (· < ·)] :
    DecidableRel (armUp (W := W)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h
    by_cases hab : a < b
    · exact isTrue ⟨rfl, hab⟩
    · exact isFalse fun ⟨_, hlt⟩ => hab hlt
  · exact isFalse fun ⟨heq, _⟩ => h heq

omit [Fintype I] [DecidableEq I] in
/-- Show that `armUp` on two vertices in the same arm is the arm order. -/
@[simp]
lemma armUp_mk_same {W : I → Type} [∀ i, LT (W i)] (i : I) (a b : W i) :
    armUp (W := W) ⟨i, a⟩ ⟨i, b⟩ ↔ a < b := by
  constructor
  · rintro ⟨_, hlt⟩
    exact hlt
  · intro hab
    exact ⟨rfl, hab⟩

omit [Fintype I] [DecidableEq I] in
/-- Show that `armUp` does not hold for vertices in different arms. -/
lemma armUp_mk_ne {W : I → Type} [∀ i, LT (W i)] {i j : I} (h : i ≠ j)
    (a : W i) (b : W j) :
    ¬ armUp (W := W) ⟨i, a⟩ ⟨j, b⟩ := by
  rintro ⟨heq, _⟩
  exact h heq

omit [Fintype I] [DecidableEq I] in
/-- Show that a vertex has a higher vertex in `armUp` if and only if it is not `⊤`. -/
lemma exists_armUp_iff_ne_top {W : I → Type} [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    (i : I) (a : W i) :
    (∃ v : Σ j, W j, armUp ⟨i, a⟩ v) ↔ a ≠ ⊤ := by
  constructor
  · rintro ⟨⟨j, b⟩, rfl, hlt⟩
    intro ha
    subst ha
    exact not_lt_of_ge le_top hlt
  · intro ha
    exact ⟨⟨i, ⊤⟩, rfl, lt_top_iff_ne_top.mpr ha⟩

/-- Only higher vertices of the same arm contribute to the sum. -/
lemma sum_armUp_eq {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)]
    (f : (Σ j, W j) → ℝ) (i : I) (a : W i) :
    (∑ v : Σ j, W j, if armUp ⟨i, a⟩ v then f v else 0) =
      ∑ b : W i, if a < b then f ⟨i, b⟩ else 0 := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp
  · intro j _ hji
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [armUp_mk_ne hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Each tight suffix gives one unit of weight to higher vertices if these vertices exist. -/
theorem armUp_hout_of_tight_suffixes
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : SubtourFeasible x)
    (ht : ∀ i (w : W i), cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2) :
    ∀ u : Σ i, W i, (∃ v, armUp u v) → (∑ v, if armUp u v then x u v else 0) = 1 := by
  rintro ⟨i, a⟩ hv
  have ha : a ≠ ⊤ := (exists_armUp_iff_ne_top i a).mp hv
  rw [sum_armUp_eq]
  exact leg_outgoing hx (Sigma.mk i) (fun _ _ h => by cases h; rfl) (ht i) a ha

/-- Unit sums for `armUp` give tight suffix cuts when the row sums are two. -/
theorem tight_suffixes_of_armUp_hout
    {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {y : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hsym : ∀ u v, y u v = y v u)
    (hdiag : ∀ u, y u u = 0)
    (hrow : ∀ u, ∑ v, y u v = 2)
    (hout : ∀ u : Σ i, W i, (∃ v, armUp u v) → (∑ v, if armUp u v then y u v else 0) = 1) :
    ∀ i (w : W i), cutWeight y
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2 := by
  intro i w
  let U : Finset (W i) := Finset.univ.filter fun t : W i => w ≤ t
  let S : Finset (Σ k, W k) := U.image (Sigma.mk i : W i → Σ k, W k)
  have hinj : Function.Injective (Sigma.mk i : W i → Σ k, W k) := fun _ _ h => by cases h; rfl
  have hcard : S.card = U.card := Finset.card_image_of_injective U hinj
  have hcross_eq : crossWeight y S S = ∑ a ∈ U, ∑ b ∈ U, y ⟨i, a⟩ ⟨i, b⟩ := by
    unfold crossWeight
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have hsplit :
      (∑ a ∈ U, ∑ b ∈ U, y ⟨i, a⟩ ⟨i, b⟩) =
        2 * ∑ a ∈ U, ∑ b ∈ U, if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0 := by
    have hterm (a b : W i) :
        y ⟨i, a⟩ ⟨i, b⟩ =
          (if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0) + (if b < a then y ⟨i, a⟩ ⟨i, b⟩ else 0) := by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [hdiag]
      · simp [hgt, not_lt_of_gt hgt]
    calc
      (∑ a ∈ U, ∑ b ∈ U, y ⟨i, a⟩ ⟨i, b⟩) =
          (∑ a ∈ U, ∑ b ∈ U, if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0) +
            ∑ a ∈ U, ∑ b ∈ U, if b < a then y ⟨i, a⟩ ⟨i, b⟩ else 0 := by
        calc
          (∑ a ∈ U, ∑ b ∈ U, y ⟨i, a⟩ ⟨i, b⟩) =
              ∑ a ∈ U, ∑ b ∈ U,
                ((if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0) +
                  (if b < a then y ⟨i, a⟩ ⟨i, b⟩ else 0)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
          _ = (∑ a ∈ U, ∑ b ∈ U, if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0) +
                ∑ a ∈ U, ∑ b ∈ U, if b < a then y ⟨i, a⟩ ⟨i, b⟩ else 0 := by
            simp_rw [Finset.sum_add_distrib]
      _ = (∑ a ∈ U, ∑ b ∈ U, if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0) +
            ∑ a ∈ U, ∑ b ∈ U, if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0 := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hsym ⟨i, b⟩ ⟨i, a⟩]
      _ = 2 * ∑ a ∈ U, ∑ b ∈ U, if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0 := by
        ring
  have hinner : ∀ a ∈ U,
      (∑ b ∈ U, if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0) = if a = ⊤ then 0 else 1 := by
    intro a haU
    have hwa : w ≤ a := (Finset.mem_filter.mp haU).2
    have hfull :
        (∑ b ∈ U, if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0) =
          ∑ b : W i, if a < b then y ⟨i, a⟩ ⟨i, b⟩ else 0 := by
      refine Finset.sum_subset (Finset.subset_univ U) ?_
      intro b _ hbU
      have hnotlt : ¬ a < b := by
        intro hab
        exact hbU (Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_of_lt (lt_of_le_of_lt hwa hab)⟩)
      simp [hnotlt]
    rw [hfull]
    by_cases hat : a = ⊤
    · subst hat
      simp
    · simp only [hat, ↓reduceIte]
      rw [← sum_armUp_eq (fun v => y ⟨i, a⟩ v) i a]
      exact hout ⟨i, a⟩ ((exists_armUp_iff_ne_top i a).mpr hat)
  have htopU : (⊤ : W i) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ ⊤, le_top⟩
  have hup_sum : (∑ a ∈ U, if a = ⊤ then (0 : ℝ) else 1) = (U.card : ℝ) - 1 := by
    have herase :
        (∑ a ∈ U, if a = ⊤ then (0 : ℝ) else 1) =
          (if (⊤ : W i) = ⊤ then (0 : ℝ) else 1) +
            ∑ a ∈ U.erase ⊤, if a = ⊤ then (0 : ℝ) else 1 :=
      (Finset.add_sum_erase U (fun a => if a = ⊤ then (0 : ℝ) else 1) htopU).symm
    have hones : (∑ a ∈ U.erase ⊤, if a = ⊤ then (0 : ℝ) else 1) = ((U.erase ⊤).card : ℝ) := by
      calc
        (∑ a ∈ U.erase ⊤, if a = ⊤ then (0 : ℝ) else 1) = ∑ _a ∈ U.erase ⊤, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          simp [(Finset.mem_erase.mp ha).1]
        _ = ((U.erase ⊤).card : ℝ) := by
          simp
    have hcard_erase : ((U.erase ⊤).card : ℝ) + 1 = (U.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one htopU
    rw [herase, hones]
    simp only [↓reduceIte, zero_add]
    linarith
  have hcross : crossWeight y S S = 2 * ((U.card : ℝ) - 1) := by
    rw [hcross_eq, hsplit, Finset.sum_congr rfl hinner, hup_sum]
  have hcut := cutWeight_eq_two_mul_card_sub hrow S
  rw [hcard, hcross] at hcut
  linarith

lemma exists_nat_two_mul_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, ∃ k : ℕ, 2 * f a = k) :
    ∃ k : ℕ, 2 * ∑ a ∈ s, f a = k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ka, hka⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨ks, hks⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    refine ⟨ka + ks, ?_⟩
    rw [Finset.sum_insert ha, mul_add, hka, hks, Nat.cast_add]

omit [Fintype I] [DecidableEq I] in
/-- Show that half-integral edge weights give half-integral values of `bundleMass`. -/
theorem bundleMass_half_integral
    {W : I → Type} [∀ i, Fintype (W i)]
    {y : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hhalf : ∀ u v : Σ i, W i, ∃ k : ℕ, 2 * y u v = k) :
    ∀ i j : I, ∃ k : ℕ, 2 * bundleMass y i j = k := by
  intro i j
  unfold bundleMass
  refine exists_nat_two_mul_sum Finset.univ (fun u : W i => ∑ v : W j, y ⟨i, u⟩ ⟨j, v⟩) ?_
  intro u _
  exact exists_nat_two_mul_sum Finset.univ (fun v : W j => y ⟨i, u⟩ ⟨j, v⟩)
    fun v _ => hhalf ⟨i, u⟩ ⟨j, v⟩

#print axioms armUp_hout_of_tight_suffixes
#print axioms tight_suffixes_of_armUp_hout
#print axioms bundleMass_half_integral

end TightChain
