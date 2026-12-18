import RailVertices
import TourPermutation

/-!
# Unit edge counts of a tour

The sum of the routes has no boundary.
After removal of one arc, the other arcs must meet each interval on a rail.
Thus at most one step of each rail can have zero count.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

open TSPRealTours TourDecomposition SelectedCutTours

def Spans (σ : Equiv.Perm (City I n)) : Prop :=
  ∀ f : City I n → ZMod 2, (∀ x, f x = f (σ x)) → ∀ x y, f x = f y

theorem tour_order {r : City I n} {l : List (City I n)} (ht : IsTour r l) :
    ∃ σ : Equiv.Perm (City I n), Spans σ ∧
      ∀ c : City I n → City I n → ℝ, pathCost c r l r = ∑ x, c x (σ x) := by
  obtain ⟨σ, ha, hc, _⟩ := exists_perm_of_isTour r l ht
  refine ⟨σ, ?_, ?_⟩
  · intro f hf x y
    have he := hc (fun z => decide (f z = f y)) (fun i => by simp only [← hf i]) x y
    simpa using he
  · intro c
    have hs : (arcs r l r).toFinset = univ.image fun x => (x, σ x) := by
      ext ⟨x,y⟩
      simp only [List.mem_toFinset, ha, mem_image, mem_univ, true_and, Prod.mk.injEq,
        exists_eq_left]
    rw [← sum_arcs_eq_pathCost c r l ht, hs, sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]

def count (P : City I n → Steps I n) (i : I) (t : Fin n) : ℕ :=
  ∑ x, (P x i t).val

def load (P : City I n → Steps I n) (i : I) : ℕ := ∑ t, count P i t

def total (P : City I n → Steps I n) : ℕ := ∑ i, load P i

omit [DecidableEq I] in
theorem load_sum (P : City I n → Steps I n) (i : I) : load P i = ∑ x, uses (P x) i := by
  unfold load count uses
  rw [sum_comm]

omit [DecidableEq I] in
theorem sum_price (w : I → ℝ) (P : City I n → Steps I n) :
    (∑ x, price w (P x)) = ∑ i, w i * (load P i : ℝ) := by
  unfold price
  rw [sum_comm]
  simp only [load_sum, Nat.cast_sum, mul_sum]

variable {R : Equiv.Perm (I × Bool)} {σ : Equiv.Perm (City I n)}
    {P : City I n → Steps I n} (hp : ∀ x, Route R x (σ x) (P x)) (hc : Spans σ)

omit [DecidableEq I] in
private theorem count_eq (P : City I n → Steps I n) (i : I) (t : Fin n) :
    (count P i t : ZMod 2) = ∑ x, P x i t := by
  simp only [count, Nat.cast_sum, ZMod.natCast_zmod_val]

include hp in
theorem closed_route (r : City I n) :
    Route R r r (fun i t => (count P i t : ZMod 2)) := by
  constructor
  · intro i s t
    simp only [count_eq, ← sum_add_distrib, (hp _).1]
    rw [sum_add_distrib, Equiv.sum_comp σ (band i s t), twice, twice]
  · intro s g hg
    simp only [count_eq, sum_mul]
    rw [sum_comm]
    simp only [(hp _).2 s g hg, sum_add_distrib]
    rw [Equiv.sum_comp σ (fun x => g (endOf s x)), twice, twice]

include hp in
theorem count_parity (i : I) (s t : Fin n) : count P i s % 2 = count P i t % 2 := by
  have h := (closed_route hp (i, 0)).1 i s t
  rw [twice] at h
  have he : (count P i s : ZMod 2) = (count P i t : ZMod 2) := add_right_cancel (h.trans (twice _).symm)
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

include hp hc in
theorem band_hit (i : I) {s t : Fin n} (hst : s ≠ t) :
    ∃ x, P x i s ≠ P x i t := by
  by_contra! hn
  have he : ∀ x, band i s t x = band i s t (σ x) := by
    intro x
    have h := (hp x).1 i s t
    rw [hn, twice] at h
    exact add_right_cancel (h.symm.trans (twice _).symm)
  have h := hc _ he (i, 0) (i, (min s t).succ)
  rcases lt_or_gt_of_ne hst with hs | hs
  · rw [min_eq_left hs.le] at h
    simp [band, show ¬ t.val < s.val + 1 by omega] at h
  · rw [min_eq_right hs.le] at h
    simp [band, show ¬ s.val < t.val + 1 by omega] at h

include hp hc in
theorem count_zero (i : I) (s t : Fin n) (hs : count P i s = 0) (ht : count P i t = 0) : s = t := by
  by_contra h
  obtain ⟨x, hx⟩ := band_hit hp hc i h
  have hu (a) (ha : count P i a = 0) : P x i a = 0 :=
    (ZMod.val_eq_zero _).mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ha x (mem_univ x))
  exact hx ((hu _ hs).trans (hu _ ht).symm)

include hp hc in
theorem other_arcs (i : I) (x : City I n) :
    uses (P x) i + (n - 1) ≤ load P i := by
  let b := fun s => ∑ y ∈ univ.erase x, (P y i s).val
  have he (s) : (P x i s).val + b s = count P i s := add_sum_erase _ (fun y => (P y i s).val) (mem_univ x)
  have hz (s t) (hs : b s = 0) (ht : b t = 0) : s = t := by
    by_contra h
    obtain ⟨y, hy⟩ := band_hit hp hc i h
    by_cases hxy : y = x
    · subst y
      have hq := count_parity hp i s t
      rw [← he, ← he, hs, ht, add_zero, add_zero,
        Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hq
      exact hy (ZMod.val_injective _ hq)
    have hu (a) (ha : b a = 0) : P y i a = 0 :=
      (ZMod.val_eq_zero _).mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ha y
        (mem_erase.mpr ⟨hxy, mem_univ _⟩))
    exact hy ((hu _ hs).trans (hu _ ht).symm)
  have hb : (univ.filter fun s => b s = 0).card ≤ 1 :=
    card_le_one.mpr fun s hs t ht => hz s t (mem_filter.mp hs).2 (mem_filter.mp ht).2
  have hl : n - 1 ≤ ∑ s, b s := by
    have hl' := sum_le_sum (s := univ) (fun s _ =>
      show 1 ≤ b s + (if b s = 0 then 1 else 0) by split <;> omega)
    rw [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin, sum_add_distrib,
      ← card_filter] at hl'
    omega
  apply (Nat.add_le_add_left hl _).trans_eq
  unfold uses load
  rw [← sum_add_distrib]
  exact sum_congr rfl fun s _ => he s

#print axioms other_arcs

end
end RailBridge.Subdivision
