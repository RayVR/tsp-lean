import RankRounding

/-!
# Integral rounding for optional groups

Some elements are in a group with total mass two, and other elements have no group.
One extra element of zero cost makes the mass of the ungrouped elements an integer.
Then `rank_round` on `Option E` gives an integral set that obeys all constraints.
-/

namespace RailBridge
open Finset

open Function

theorem slot_round {E R : Type} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
    (r : Finset E → ℕ) (hr : ∀ P Q, r P + r Q ≤ r (P ∪ Q) + r (P ∩ Q))
    (g : E → Option R) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hm : ∀ j, (∑ e ∈ univ.filter (fun e => g e = some j), x e) = 2)
    (hfit : ∀ P, (r P : ℝ) ≤ ∑ e ∈ P, x e) (w : E → ℝ) :
    ∃ F : Finset E, (∀ j, (F.filter fun e => g e = some j).card = 2) ∧
      (∀ P, (r P : ℝ) ≤ ∑ e ∈ P, if e ∈ F then (1 : ℝ) else 0) ∧
      (∑ e ∈ F, w e) ≤ ∑ e, x e * w e := by
  let s : ℝ := ∑ e ∈ univ.filter (fun e => g e = none), x e
  let k : ℕ := ⌈s⌉₊
  have hs0 : 0 ≤ s := sum_nonneg fun e _ => (hx e).1
  let r' : Finset (Option E) → ℕ := fun P => r P.eraseNone
  let g' : Option E → Option R
    | none => none
    | some e => g e
  let m' : Option R → ℕ
    | none => k
    | some _ => 2
  let x' : Option E → ℝ
    | none => (k : ℝ) - s
    | some e => x e
  let w' : Option E → ℝ
    | none => 0
    | some e => w e
  have hr' : ∀ P Q : Finset (Option E), r' P + r' Q ≤ r' (P ∪ Q) + r' (P ∩ Q) := by
    intro P Q
    simpa only [r', eraseNone_union, eraseNone_inter] using hr P.eraseNone Q.eraseNone
  have hbox : ∀ o : Option E, 0 ≤ x' o ∧ x' o ≤ 1 := by
    rintro (_ | e)
    · dsimp only [x', k]
      exact ⟨sub_nonneg.mpr (Nat.le_ceil s),
        by linarith [Nat.ceil_lt_add_one hs0]⟩
    · exact hx e
  have hx' : x' ∈ rankSection r' g' m' := by
    refine ⟨hbox, ?_, ?_⟩
    · rintro (_ | j)
      · have hfilt : univ.filter (fun o => g' o = none) =
            insert none ((univ.filter fun e => g e = none).map Embedding.some) := by
          ext (_ | e) <;> simp [g']
        rw [hfilt, sum_insert (by simp), sum_map]
        change ((k : ℝ) - s) + s = (k : ℝ)
        ring
      · have hfilt : univ.filter (fun o => g' o = some j) =
            (univ.filter fun e => g e = some j).map Embedding.some := by
          ext (_ | e) <;> simp [g']
        rw [hfilt, sum_map]
        simpa [m', Embedding.some, x'] using hm j
    · intro P
      calc
        (r' P : ℝ) ≤ ∑ e ∈ P.eraseNone, x e := hfit P.eraseNone
        _ = ∑ o ∈ P.eraseNone.map Embedding.some, x' o := by
          rw [sum_map]
          rfl
        _ ≤ ∑ o ∈ P, x' o :=
          sum_le_sum_of_subset_of_nonneg (by rw [map_some_eraseNone]; apply erase_subset)
            fun o _ _ => (hbox o).1
  obtain ⟨F', hcard', hfit', hcost'⟩ := rank_round hr' hx' w'
  refine ⟨F'.eraseNone, ?_, ?_, ?_⟩
  · intro j
    have hfilt : F'.filter (fun o => g' o = some j) =
        (F'.eraseNone.filter fun e => g e = some j).map Embedding.some := by
      ext (_ | e) <;> simp [g', mem_eraseNone]
    have h := hcard' (some j)
    rw [hfilt, card_map] at h
    exact h
  · intro P
    have h := hfit' (P.map Embedding.some)
    rw [sum_map] at h
    dsimp only [r'] at h
    rw [eraseNone_map_some] at h
    simpa only [Embedding.some_apply, mem_eraseNone] using h
  · have hlhs : (∑ e ∈ F'.eraseNone, w e) = ∑ o ∈ F', w' o := by
      calc
        (∑ e ∈ F'.eraseNone, w e) = ∑ o ∈ F'.eraseNone.map Embedding.some, w' o := by
          rw [sum_map]
          rfl
        _ = ∑ o ∈ F', w' o := by
          rw [map_some_eraseNone]
          apply sum_subset (erase_subset _ _)
          intro o ho hnot
          have : o = none := by simpa [ho] using hnot
          rw [this]
    have hrhs : (∑ o : Option E, x' o * w' o) = ∑ e : E, x e * w e := by
      rw [Fintype.sum_option]
      simp [w', x']
    rw [hlhs, ← hrhs]
    exact hcost'

#print axioms slot_round

end RailBridge
