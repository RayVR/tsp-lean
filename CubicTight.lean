import CubicSlots

/-!
# Three-edge cuts in a uniform list of perfect matchings

Each perfect matching uses an odd number of edges of a three-edge cut.
The mean count is one. Thus each matching uses one of the three edges.
-/

namespace Hexagon

open Finset RailBridge

private theorem cut_out_zmod {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (w : Wiring V E) (M : Finset E) (hp : ∀ v, ∃! i, w.edge v i ∈ M) (g : V → Bool) :
    ((∑ e, if e ∈ M then 0 else jump (g (w.ends e).1) (g (w.ends e).2) : ℕ) : ZMod 2) = 0 := by
  let b : Bool → ZMod 2 := fun x => if x then 1 else 0
  have hslot := w.slot_sum (fun v i => if w.edge v i ∈ M then (0 : ZMod 2) else b (g v))
  have hlhs : (∑ v, ∑ i : Slot, if w.edge v i ∈ M then (0 : ZMod 2) else b (g v)) = 0 := by
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨i₀, hi₀, huniq⟩ := hp v
    have hiff : ∀ i : Slot, w.edge v i ∈ M ↔ i = i₀ :=
      fun i => ⟨huniq i, fun h => h ▸ hi₀⟩
    simp_rw [hiff]
    rw [Fin.sum_univ_three]
    dsimp only [b]
    fin_cases i₀ <;> cases g v <;> decide
  rw [hlhs] at hslot
  rw [Nat.cast_sum, hslot]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [w.port_edge]
  by_cases he : e ∈ M
  · simp [he]
  · simp only [he, ↓reduceIte, Wiring.ends]
    have hbool : ∀ x y : Bool, ((jump x y : ℕ) : ZMod 2) = b y + b x := by decide
    exact hbool _ _

theorem tight_matching {V E J : Type} [Fintype V] [Fintype E] [DecidableEq E] [Fintype J]
    (w : Wiring V E) (F : J → Finset E)
    (hp : ∀ j v, ∃! i, w.edge v i ∈ F j)
    (hf : ∀ e, 3 * (univ.filter fun j => e ∈ F j).card = Fintype.card J)
    (g : V → Bool) (h3 : boundary w.ends g = 3) (j : J) :
    (∑ e, if e ∈ F j then jump (g (w.ends e).1) (g (w.ends e).2) else 0) = 1 ∧
    ∃ e, e ∉ F j ∧ g (w.ends e).1 ≠ g (w.ends e).2 := by
  let c : J → ℕ := fun k => ∑ e, if e ∈ F k then jump (g (w.ends e).1) (g (w.ends e).2) else 0
  let u : J → ℕ := fun k => ∑ e, if e ∈ F k then 0 else jump (g (w.ends e).1) (g (w.ends e).2)
  have hadd (k : J) : c k + u k = 3 := by
    rw [← h3, boundary, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ F k <;> simp [he]
  have hpos (k : J) : 1 ≤ c k := by
    by_contra h0
    have hc0 : c k = 0 := by omega
    have hu3 : u k = 3 := by have := hadd k; omega
    have hz := cut_out_zmod w (F k) (hp k) g
    change ((u k : ℕ) : ZMod 2) = 0 at hz
    rw [hu3] at hz
    exact absurd hz (by decide)
  have hsum3 : 3 * ∑ k, c k = 3 * Fintype.card J := by
    calc
      3 * ∑ k, c k
          = ∑ k, ∑ e, 3 * (if e ∈ F k then jump (g (w.ends e).1) (g (w.ends e).2) else 0) := by
            simp_rw [c, mul_sum]
      _ = ∑ e, ∑ k, 3 * (if e ∈ F k then jump (g (w.ends e).1) (g (w.ends e).2) else 0) :=
            sum_comm
      _ = ∑ e, (3 * (univ.filter fun k => e ∈ F k).card) *
            jump (g (w.ends e).1) (g (w.ends e).2) := by
            refine sum_congr rfl fun e _ => ?_
            rw [card_filter, mul_assoc, sum_mul, mul_sum]
            refine sum_congr rfl fun k _ => ?_
            by_cases he : e ∈ F k <;> simp [he, mul_assoc]
      _ = ∑ e, Fintype.card J * jump (g (w.ends e).1) (g (w.ends e).2) := by
            simp_rw [hf]
      _ = Fintype.card J * boundary w.ends g := by
            rw [← mul_sum, boundary]
      _ = 3 * Fintype.card J := by
            rw [h3, mul_comm]
  have hsum : ∑ k : J, c k = ∑ _k : J, 1 := by
    have h1 : ∑ k : J, c k = Fintype.card J := by omega
    simpa [sum_const, card_univ] using h1
  have hcj : c j = 1 := by
    have hall := (sum_eq_sum_iff_of_le (fun k _ => hpos k)).mp hsum.symm
    exact (hall j (mem_univ j)).symm
  refine ⟨hcj,?_⟩
  have huj : u j ≠ 0 := by
    have := hadd j
    omega
  obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero huj
  refine ⟨e, ?_, ?_⟩
  · intro hm
    simp [hm] at he
  · intro heq
    simp [jump, heq] at he

#print axioms tight_matching

end Hexagon
