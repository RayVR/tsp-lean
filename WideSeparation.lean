import GapGraph
import CycleMatching

/-!
# Three-vertex connectivity from odd regular cuts

Let a multigraph have odd degree `k` at each vertex and minimum cut size `k`.
Take two disjoint nonempty sets of vertices with no edge between them.
The complement of their union has three or more vertices.
-/

namespace CircuitSwitch

open Finset

private def cut {I E : Type} [DecidableEq I] [Fintype E]
    (d : E → I × I) (X : Finset I) : ℕ :=
  RailBridge.boundary d (fun i => decide (i ∈ X))

private def cross {I : Type} [DecidableEq I]
    (u : I) (X : Finset I) (x y : I) : ℕ :=
  if (x = u ∧ y ∈ X) ∨ (y = u ∧ x ∈ X) then 1 else 0

private theorem cut_ge {I E : Type} [DecidableEq I] [Fintype E]
    {d : E → I × I} {k : ℕ}
    (hcut : ∀ f : I → Bool, PathSubtour.Nonconstant f → k ≤ RailBridge.boundary d f)
    {X : Finset I} {a b : I} (ha : a ∈ X) (hb : b ∉ X) :
    k ≤ cut d X :=
  hcut (fun i => decide (i ∈ X)) ⟨a, b, by simp [ha, hb]⟩

private theorem sep_edge {I : Type} [DecidableEq I] {A B S : Finset I}
    (hd : Disjoint A B) (hS : ∀ z, z ∈ S ↔ z ∉ A ∧ z ∉ B)
    {x y : I} (h1 : x ∈ A → y ∉ B) (h2 : y ∈ A → x ∉ B) :
    RailBridge.jump (decide (x ∈ A)) (decide (y ∈ A)) +
      RailBridge.jump (decide (x ∈ B)) (decide (y ∈ B)) +
      (if x ∈ S ∧ y ∈ S then 2 else 0) =
    (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
  have hAB : ∀ z, z ∈ A → z ∉ B := fun z hz => disjoint_left.mp hd hz
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · simp [RailBridge.jump, hS, hxA, hyA, hAB x hxA, hAB y hyA]
  · simp [RailBridge.jump, hS, hxA, hyA, hAB x hxA, h1 hxA]
  · simp [RailBridge.jump, hS, hxA, hyA, hAB y hyA, h2 hyA]
  · by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;>
      simp [RailBridge.jump, hS, hxA, hyA, hxB, hyB]

private theorem u_end {I : Type} [DecidableEq I] {X Y : Finset I} {u x y : I}
    (hd : Disjoint X Y) (huX : u ∉ X) (huY : u ∉ Y)
    (hno : ¬ ((x ∉ X ∧ x ∉ Y) ∧ (y ∉ X ∧ y ∉ Y))) :
    (x ≠ u ∧ y ≠ u) ∨
      (x = u ∧ y ≠ u ∧ ((y ∈ X ∧ y ∉ Y) ∨ (y ∈ Y ∧ y ∉ X))) ∨
      (y = u ∧ x ≠ u ∧ ((x ∈ X ∧ x ∉ Y) ∨ (x ∈ Y ∧ x ∉ X))) := by
  have hdisj : ∀ z, z ∈ X ∨ z ∈ Y → (z ∈ X ∧ z ∉ Y) ∨ (z ∈ Y ∧ z ∉ X) := by
    rintro z (hz | hz)
    · exact Or.inl ⟨hz, disjoint_left.mp hd hz⟩
    · exact Or.inr ⟨hz, disjoint_right.mp hd hz⟩
  by_cases hx : x = u
  · subst hx
    have hy : y ∈ X ∨ y ∈ Y := by tauto
    have hyu : y ≠ x := by rintro rfl; rcases hy with h | h <;> contradiction
    exact Or.inr (Or.inl ⟨rfl, hyu, hdisj y hy⟩)
  · by_cases hy : y = u
    · subst hy
      have hx' : x ∈ X ∨ x ∈ Y := by tauto
      exact Or.inr (Or.inr ⟨rfl, hx, hdisj x hx'⟩)
    · exact Or.inl ⟨hx, hy⟩

private theorem shift_cut {I E : Type} [DecidableEq I] [Fintype E]
    {d : E → I × I} {X Y : Finset I} {u : I}
    (hd : Disjoint X Y) (huX : u ∉ X) (huY : u ∉ Y)
    (hno : ∀ e, ¬ (((d e).1 ∉ X ∧ (d e).1 ∉ Y) ∧ ((d e).2 ∉ X ∧ (d e).2 ∉ Y))) :
    cut d (insert u X) + ∑ e, cross u X (d e).1 (d e).2 =
      cut d X + ∑ e, cross u Y (d e).1 (d e).2 := by
  simp only [cut, RailBridge.boundary, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases u_end hd huX huY (hno e) with
      ⟨hx, hy⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;>
    simp [RailBridge.jump, cross, huX, huY, *]

/-- An odd `k`-regular multigraph with minimum cut `k` is 3-vertex-connected. -/
theorem after_of_wide {I E : Type} {k : ℕ} [Fintype I] [DecidableEq I] [Fintype E]
    (hk : Odd k) (p : (E × Bool) ≃ (I × Fin k))
    (hcut : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      k ≤ RailBridge.boundary (fun e => ((p (e, false)).1, (p (e, true)).1)) f) :
    After (fun z => (p z).1) ∅ := by
  let d : E → I × I := fun e => ((p (e, false)).1, (p (e, true)).1)
  intro A B ⟨a, ha⟩ ⟨b, hb⟩ hd hno
  by_contra hlt
  set S : Finset I := (A ∪ B)ᶜ
  have hS : ∀ z, z ∈ S ↔ z ∉ A ∧ z ∉ B := by simp [S]
  have hdegS : (∑ e, ((if (d e).1 ∈ S then 1 else 0) + (if (d e).2 ∈ S then 1 else 0))) =
      k * S.card := by
    have h := CyclePorts.port_regular p (fun i => if i ∈ S then 1 else 0)
    simpa [d, sum_boole] using h
  have hsum : cut d A + cut d B + ∑ e, (if (d e).1 ∈ S ∧ (d e).2 ∈ S then 2 else 0) =
      k * S.card := by
    rw [← hdegS]
    simp only [cut, RailBridge.boundary, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => sep_edge hd hS ?_ ?_
    · exact fun h => hno e (by simp) false h
    · exact fun h => hno e (by simp) true h
  have hA : k ≤ cut d A := cut_ge hcut ha (disjoint_right.mp hd hb)
  have hB : k ≤ cut d B := cut_ge hcut hb (disjoint_left.mp hd ha)
  rcases hk with ⟨m, rfl⟩
  have hScard : S.card = 2 := by
    by_contra hne
    have h1 : S.card ≤ 1 := by omega
    have hmul : (2 * m + 1) * S.card ≤ (2 * m + 1) * 1 := Nat.mul_le_mul_left _ h1
    omega
  rw [hScard] at hsum
  have hAeq : cut d A = 2 * m + 1 := by omega
  have hBeq : cut d B = 2 * m + 1 := by omega
  have hSS0 : ∑ e, (if (d e).1 ∈ S ∧ (d e).2 ∈ S then 2 else 0) = 0 := by omega
  have hnoS : ∀ e, ¬ (((d e).1 ∉ A ∧ (d e).1 ∉ B) ∧ ((d e).2 ∉ A ∧ (d e).2 ∉ B)) := by
    intro e he
    have hle := single_le_sum (f := fun e => if (d e).1 ∈ S ∧ (d e).2 ∈ S then 2 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ e)
    have hmem : (d e).1 ∈ S ∧ (d e).2 ∈ S := ⟨(hS _).mpr he.1, (hS _).mpr he.2⟩
    simp [hmem] at hle
    omega
  obtain ⟨u, huS⟩ : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨huA, huB⟩ := (hS u).mp huS
  have hdegu : (∑ e, cross u A (d e).1 (d e).2) + (∑ e, cross u B (d e).1 (d e).2) = 2 * m + 1 := by
    have h := CyclePorts.port_regular p (fun i => if i = u then 1 else 0)
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, mul_one] at h
    rw [← h, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rcases u_end hd huA huB (hnoS e) with
        ⟨hx, hy⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;>
      simp [cross, d, huA, huB, *]
  have hshiftA := shift_cut hd huA huB hnoS
  have hshiftB := shift_cut hd.symm huB huA (fun e h => hnoS e ⟨⟨h.1.2, h.1.1⟩, ⟨h.2.2, h.2.1⟩⟩)
  have hbu : b ∉ insert u A := by
    simp only [mem_insert, not_or]
    exact ⟨fun h => huB (h ▸ hb), disjoint_right.mp hd hb⟩
  have hau : a ∉ insert u B := by
    simp only [mem_insert, not_or]
    exact ⟨fun h => huA (h ▸ ha), disjoint_left.mp hd ha⟩
  have hAu : 2 * m + 1 ≤ cut d (insert u A) := cut_ge hcut (mem_insert_self u A) hbu
  have hBu : 2 * m + 1 ≤ cut d (insert u B) := cut_ge hcut (mem_insert_self u B) hau
  omega

#print axioms after_of_wide

end CircuitSwitch
