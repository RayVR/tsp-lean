import JoinCuts

/-!
# Tour mixtures from two sides of a cut

The states on the two shores have the same list of contacts.
The mass condition is necessary and sufficient for a connected joint distribution.
The metric shortcut keeps the distribution independent of the cost.
-/

namespace RailBridge.Join

open Finset TSPRealTours

noncomputable section

variable {I J V W : Type} [Fintype I] [Fintype J] {n : ℕ}
  {E : I → Type} {F : J → Type} [∀ i, Fintype (E i)] [∀ j, Fintype (F j)]
  {e : ∀ i, E i → V × V} {d : ∀ j, F j → W × W} {a : Fin n → V} {b : Fin n → W}

open Classical in
theorem connected_joint_iff (hn : n = 2 ∨ n = 4)
    (hl : ∀ i, Attached (e i) a) (hr : ∀ j, Attached (d j) b)
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    (∃ w : I → J → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = p i) ∧ (∀ j, ∑ i, w i j = q j) ∧
      ∀ i j, 0 < w i j → Connected (edges (e i) a (d j) b) univ) ↔
    ∀ s, (∑ i, if Obstructs (e i) a s then p i else 0) +
      (∑ j, if Obstructs (d j) b s then q j else 0) ≤ 1 := by
  simp_rw [connected_iff (by omega : 0 < n) (hl _) (hr _)]
  exact joint_iff (fun i => Obstructs (e i) a) (fun j => Obstructs (d j) b)
    (fun i => unique_obstruction hn (hl i)) (fun j => unique_obstruction hn (hr j))
    p q hp hq hp1 hq1

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [Fintype I] [Fintype J] in
theorem joint_tour (hn : 0 < n) (hl : ∀ i, Attached (e i) a)
    (hr : ∀ j, Attached (d j) b) (r : V ⊕ W) (i : I) (j : J)
    (hc : Connected (edges (e i) a (d j) b) univ) :
    ∃ l, IsTour r l ∧ ∀ c : V ⊕ W → V ⊕ W → ℝ, (∀ x y, c x y = c y x) →
      (∀ x, c x x = 0) → (∀ x y z, c x z ≤ c x y + c y z) →
      pathCost c r l r ≤
      (∑ x, c (.inl (e i x).1) (.inl (e i x).2)) +
      ((∑ y, c (.inr (d j y).1) (.inr (d j y).2)) + ∑ k, c (.inl (a k)) (.inr (b k))) := by
  classical
  let k : Fin n := ⟨0, hn⟩
  haveI : Nontrivial (V ⊕ W) := ⟨.inl (a k), .inr (b k), by simp⟩
  simpa only [Fintype.sum_sum_type, edges] using
    parity_tour r (edges (e i) a (d j) b) (join_even (hl i) (hr j))
      (fun f hf => hc f (fun x _ => hf x))

open Classical in
theorem joint_tours (hn : n = 2 ∨ n = 4)
    (hl : ∀ i, Attached (e i) a) (hr : ∀ j, Attached (d j) b)
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (hm : ∀ s, (∑ i, if Obstructs (e i) a s then p i else 0) +
      (∑ j, if Obstructs (d j) b s then q j else 0) ≤ 1) (r : V ⊕ W) :
    ∃ (w : I → J → ℝ) (l : I → J → List (V ⊕ W)),
      (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = p i) ∧ (∀ j, ∑ i, w i j = q j) ∧
      (∀ i j, 0 < w i j → IsTour r (l i j)) ∧
      ∀ c : V ⊕ W → V ⊕ W → ℝ, (∀ x y, c x y = c y x) →
        (∀ x, c x x = 0) → (∀ x y z, c x z ≤ c x y + c y z) →
        (∑ i, ∑ j, w i j * pathCost c r (l i j) r) ≤
        (∑ i, p i * ∑ x, c (.inl (e i x).1) (.inl (e i x).2)) +
        (∑ j, q j * ∑ y, c (.inr (d j y).1) (.inr (d j y).2)) +
        ∑ k, c (.inl (a k)) (.inr (b k)) := by
  obtain ⟨w, hw, hu, hv, hconn⟩ := (connected_joint_iff hn hl hr p q hp hq hp1 hq1).mpr hm
  choose! l ht hcost using fun i j (hij : 0 < w i j) =>
    joint_tour (by omega : 0 < n) hl hr r i j (hconn i j hij)
  refine ⟨w, l, hw, hu, hv, ht, ?_⟩
  intro c hc hz htri
  let L := fun i => ∑ x, c (.inl (e i x).1) (.inl (e i x).2)
  let R := fun j => ∑ y, c (.inr (d j y).1) (.inr (d j y).2)
  let C := ∑ k, c (.inl (a k)) (.inr (b k))
  calc
    _ ≤ ∑ i, ∑ j, w i j * (L i + (R j + C)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rcases (hw i j).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hcost i j h c hc hz htri) h.le
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [sum_comm (f := fun i j => w i j * R j)]
      simp only [← sum_mul, hu, hv, hp1, one_mul, ← add_assoc]
      rfl

#print axioms connected_joint_iff
#print axioms joint_tours

end
end RailBridge.Join
