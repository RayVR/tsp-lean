import Petersen

/-!
# Positive cycles of the Petersen graph

Each set of nine vertices of the Petersen graph has a cycle. Each pair
of distinct nonadjacent vertices has a Hamiltonian path in the Petersen
graph.
-/

namespace Petersen
open TSPRealTours SelectedCutTours

private def rot (i : City) : City :=
  match i.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  | 5 => 6 | 6 => 7 | 7 => 8 | 8 => 9 | _ => 5

private def swap (i : City) : City :=
  match i.val with
  | 0 => 5 | 1 => 7 | 2 => 9 | 3 => 6 | 4 => 8
  | 5 => 0 | 6 => 2 | 7 => 4 | 8 => 1 | _ => 3

private def move (u x : City) : City :=
  if u.val < 5 then rot^[u.val] x else rot^[u.val - 5] (swap x)

private def unmove (u x : City) : City :=
  if u.val < 5 then rot^[(5 - u.val) % 5] x else swap^[3] (rot^[(10 - u.val) % 5] x)

private theorem rot_adj : ∀ x y : City, adj (rot x) (rot y) = adj x y := by decide +kernel

private theorem swap_adj : ∀ x y : City, adj (swap x) (swap y) = adj x y := by decide +kernel

private theorem rot_iter_adj (n : ℕ) (x y : City) :
    adj (rot^[n] x) (rot^[n] y) = adj x y := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Function.iterate_succ_apply'] using (rot_adj _ _).trans ih

private theorem move_adj (u x y : City) : adj (move u x) (move u y) = adj x y := by
  unfold move
  split_ifs
  · exact rot_iter_adj _ _ _
  · exact (rot_iter_adj _ _ _).trans (swap_adj _ _)

private theorem move_left_inv : ∀ u x : City, unmove u (move u x) = x := by decide +kernel

private theorem move_right_inv : ∀ u x : City, move u (unmove u x) = x := by decide +kernel

private theorem move_zero : ∀ u : City, move u 0 = u := by decide +kernel

private theorem move_inj (u : City) : Function.Injective (move u) := fun x y h => by
  rw [← move_left_inv u x, ← move_left_inv u y, h]

private theorem arcs_map (f : City → City) (a z : City) (l : List City) :
    arcs (f a) (l.map f) (f z) = (arcs a l z).map (fun e => (f e.1, f e.2)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [arcs_cons, ih b]

private def del0 : List City := [2, 3, 4, 9, 7, 5, 8, 6]

private theorem del0_ok :
    ((1 : City) :: del0).Nodup ∧ (0 : City) ∉ (1 : City) :: del0 ∧
    (∀ v : City, v ≠ 0 → v ∈ (1 : City) :: del0) ∧
    (∀ e ∈ arcs (1 : City) del0 1, adj e.1 e.2 = true) := by
  decide +kernel

private def basePath (v : City) : List City :=
  match v.val with
  | 2 => [1, 6, 8, 5, 7, 9, 4, 3, 2]
  | 3 => [1, 2, 7, 5, 8, 6, 9, 4, 3]
  | 6 => [1, 2, 3, 4, 9, 7, 5, 8, 6]
  | 7 => [1, 2, 3, 4, 9, 6, 8, 5, 7]
  | 8 => [1, 6, 9, 4, 3, 2, 7, 5, 8]
  | _ => [1, 6, 8, 5, 7, 2, 3, 4, 9]

private theorem basePath_ok : ∀ v : City, v ≠ 0 → adj 0 v = false →
    (basePath v).Nodup ∧ (0 : City) ∉ basePath v ∧ (∀ w : City, w = 0 ∨ w ∈ basePath v) ∧
    (∀ e ∈ arcs (0 : City) (basePath v) 0, adj e.1 e.2 = true ∨ e = (v, 0)) := by
  decide +kernel

/-- The other nine vertices form a cycle of graph edges. -/
theorem deletion (i : City) : ∃ (r : City) (l : List City), (r::l).Nodup ∧ i ∉ r::l ∧
    (∀ v : City, v ≠ i → v ∈ r::l) ∧ (∀ e ∈ arcs r l r, adj e.1 e.2 = true) := by
  let f := move i
  have hf0 : f 0 = i := move_zero i
  refine ⟨f 1, del0.map f, ?_, ?_, ?_, ?_⟩
  · simpa [List.map_cons] using del0_ok.1.map (move_inj i)
  · rw [← hf0, ← List.map_cons, List.mem_map_of_injective (move_inj i)]
    exact del0_ok.2.1
  · intro v hvi
    have hne : unmove i v ≠ 0 := fun h => hvi <| by
      rw [← move_right_inv i v, h, move_zero]
    rw [← move_right_inv i v, ← List.map_cons, List.mem_map_of_injective (move_inj i)]
    exact del0_ok.2.2.1 _ hne
  · intro e he
    rw [arcs_map, List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩
    rw [move_adj]
    exact del0_ok.2.2.2 p hp

/-- A Hamiltonian cycle uses only graph edges and the arc `(v, u)`. -/
theorem maximal (u v : City) (huv : u ≠ v) (hn : adj u v = false) :
    ∃ l, IsTour u l ∧ ∀ e ∈ arcs u l u, adj e.1 e.2 = true ∨ e = (v,u) := by
  let f := move u
  have hf0 : f 0 = u := move_zero u
  let v' := unmove u v
  have hv' : v' ≠ 0 := fun h => huv <| by
    rw [← move_right_inv u v, show unmove u v = 0 from h, move_zero]
  have hn' : adj 0 v' = false := by
    rw [← move_adj u 0 v', move_zero, move_right_inv]
    exact hn
  have h := basePath_ok v' hv' hn'
  refine ⟨(basePath v').map f, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact h.1.map (move_inj u)
  · rw [← hf0, List.mem_map_of_injective (move_inj u)]
    exact h.2.1
  · intro w
    rcases h.2.2.1 (unmove u w) with hw | hw
    · left
      rw [← move_right_inv u w, hw, move_zero]
    · right
      rw [← move_right_inv u w]
      exact List.mem_map_of_mem hw
  · intro e he
    rw [← hf0, arcs_map, List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩
    rcases h.2.2.2 p hp with hadj | rfl
    · left
      rw [move_adj]
      exact hadj
    · right
      simp [f, v', move_right_inv, move_zero]

#print axioms deletion
#print axioms maximal

end Petersen
