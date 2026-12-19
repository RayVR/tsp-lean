import BridgeExchange

/-!
# Laminar property of single-edge cuts

In a connected graph, `A` and `B` do not contain the root vertex `r`.
Each set crosses one edge of the graph.
Then `A ⊆ B`, `B ⊆ A`, or `A` and `B` are disjoint.
If all four regions are nonempty, a maximum of two edges connect different regions.
Then a function from the four regions to `Bool` has two different values, but it is
constant on each edge.
-/

namespace RailBridge

open Finset

private theorem exists_ne_three (x y w : Bool × Bool) :
    ∃ z : Bool × Bool, z ≠ x ∧ z ≠ y ∧ z ≠ w := by
  by_contra h
  push_neg at h
  let four : Finset (Bool × Bool) :=
    {(false, false), (false, true), (true, false), (true, true)}
  have hsub : four ⊆ {x, y, w} := by
    intro z _
    by_cases hzx : z = x
    · simp [hzx]
    · by_cases hzy : z = y
      · simp [hzy]
      · simp [h z hzx hzy]
  have hle : ({x, y, w} : Finset (Bool × Bool)).card ≤ 3 :=
    (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  have hfour : four.card = 4 := by decide
  have hcard := card_le_card hsub
  omega

private theorem exists_bool_map_of_two_pairs (a₁ b₁ a₂ b₂ : Bool × Bool) :
    ∃ g : Bool × Bool → Bool,
      g a₁ = g b₁ ∧ g a₂ = g b₂ ∧ ∃ x y : Bool × Bool, g x ≠ g y := by
  by_cases h : a₂ = a₁ ∨ a₂ = b₁ ∨ b₂ = a₁ ∨ b₂ = b₁
  · have hz : ∃ z : Bool × Bool, z ≠ a₁ ∧ z ≠ b₁ ∧ z ≠ a₂ ∧ z ≠ b₂ := by
      rcases h with heq | heq | heq | heq
      · obtain ⟨z, h1, h2, h3⟩ := exists_ne_three a₁ b₁ b₂
        exact ⟨z, h1, h2, heq ▸ h1, h3⟩
      · obtain ⟨z, h1, h2, h3⟩ := exists_ne_three a₁ b₁ b₂
        exact ⟨z, h1, h2, heq ▸ h2, h3⟩
      · obtain ⟨z, h1, h2, h3⟩ := exists_ne_three a₁ b₁ a₂
        exact ⟨z, h1, h2, h3, heq ▸ h1⟩
      · obtain ⟨z, h1, h2, h3⟩ := exists_ne_three a₁ b₁ a₂
        exact ⟨z, h1, h2, h3, heq ▸ h2⟩
    obtain ⟨z, hza₁, hzb₁, hza₂, hzb₂⟩ := hz
    refine ⟨fun p => decide (p = z), ?_, ?_, z, a₁, ?_⟩
    · simp [Ne.symm hza₁, Ne.symm hzb₁]
    · simp [Ne.symm hza₂, Ne.symm hzb₂]
    · simp [Ne.symm hza₁]
  · push_neg at h
    rcases h with ⟨ha₂a₁, ha₂b₁, hb₂a₁, hb₂b₁⟩
    refine ⟨fun p => decide (p = a₁ ∨ p = b₁), ?_, ?_, a₁, a₂, ?_⟩
    · simp
    · simp [ha₂a₁, ha₂b₁, hb₂a₁, hb₂b₁]
    · simp [ha₂a₁, ha₂b₁]

/-- Prove `A ⊆ B ∨ B ⊆ A ∨ Disjoint A B` for single-edge cuts `A` and `B` without `r`. -/
theorem bridge_laminar {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → V × V) (T : Finset E) (hc : Connected ends T) (r : V)
    (A B : Finset V) (ha : r ∉ A) (hb : r ∉ B)
    (hA : (T.filter fun e => decide ((ends e).1 ∈ A) ≠ decide ((ends e).2 ∈ A)).card = 1)
    (hB : (T.filter fun e => decide ((ends e).1 ∈ B) ≠ decide ((ends e).2 ∈ B)).card = 1) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hAB, hBA, hDisj⟩
  obtain ⟨vAB, hvABA, hvABB⟩ := not_subset.mp hAB
  obtain ⟨vBA, hvBAB, hvBAA⟩ := not_subset.mp hBA
  obtain ⟨vBoth, hvBothA, hvBothB⟩ := not_disjoint_iff.mp hDisj
  obtain ⟨eA, heA⟩ := card_eq_one.mp hA
  obtain ⟨eB, heB⟩ := card_eq_one.mp hB
  let label : V → Bool × Bool := fun v => (decide (v ∈ A), decide (v ∈ B))
  have hsurj : ∀ p : Bool × Bool, ∃ v : V, label v = p := by
    rintro ⟨a, b⟩
    cases a <;> cases b
    · exact ⟨r, by simp [label, ha, hb]⟩
    · exact ⟨vBA, by simp [label, hvBAA, hvBAB]⟩
    · exact ⟨vAB, by simp [label, hvABA, hvABB]⟩
    · exact ⟨vBoth, by simp [label, hvBothA, hvBothB]⟩
  obtain ⟨g, hgeA, hgeB, x, y, hxy⟩ :=
    exists_bool_map_of_two_pairs
      (label (ends eA).1) (label (ends eA).2)
      (label (ends eB).1) (label (ends eB).2)
  have hconst : ∀ e ∈ T, g (label (ends e).1) = g (label (ends e).2) := by
    intro e he
    by_cases hcrossA : decide ((ends e).1 ∈ A) ≠ decide ((ends e).2 ∈ A)
    · have heMem : e ∈ T.filter fun e => decide ((ends e).1 ∈ A) ≠ decide ((ends e).2 ∈ A) :=
        mem_filter.mpr ⟨he, hcrossA⟩
      rw [heA, mem_singleton] at heMem
      subst heMem
      exact hgeA
    · push_neg at hcrossA
      by_cases hcrossB : decide ((ends e).1 ∈ B) ≠ decide ((ends e).2 ∈ B)
      · have heMem : e ∈ T.filter fun e => decide ((ends e).1 ∈ B) ≠ decide ((ends e).2 ∈ B) :=
          mem_filter.mpr ⟨he, hcrossB⟩
        rw [heB, mem_singleton] at heMem
        subst heMem
        exact hgeB
      · push_neg at hcrossB
        have hlab : label (ends e).1 = label (ends e).2 :=
          Prod.ext hcrossA hcrossB
        exact congrArg g hlab
  obtain ⟨vx, hvx⟩ := hsurj x
  obtain ⟨vy, hvy⟩ := hsurj y
  have hfg : g (label vx) = g (label vy) := hc (fun v => g (label v)) hconst vx vy
  rw [hvx, hvy] at hfg
  exact hxy hfg

#print axioms RailBridge.bridge_laminar

end RailBridge
