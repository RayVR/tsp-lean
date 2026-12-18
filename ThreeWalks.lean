import SwitchBound

/-!
# Three fixed tours from a partition of the second set of edges

The first walk uses a full cycle. The next two use complementary
parts of that cycle and the same parity correction. Each of these
two walks uses one copy of each correction edge for connectivity.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Nontrivial V]

private theorem fixed_choice
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) {A B : Equiv.Perm I}
    {p q u v : I → Bool} {U P Q F : Finset I}
    (hfit : Fits A B p q u v U P Q)
    (hconn : Connected (capEnds A B) (capSet false P ∪ capSet true F ∪ capSet true Q)) :
    let e := ports r L A B p q u v
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c r l r ≤
        (∑ i, line c (L i)) + (∑ i ∈ Uᶜ, line c (L i)) +
        ((∑ i ∈ P, c (e (false, i)).1 (e (false, i)).2) +
          ∑ i ∈ Q, c (e (true, i)).1 (e (true, i)).2) +
        2 * ∑ i ∈ F \ Q, c (e (true, i)).1 (e (true, i)).2 := by
  intro e
  have hconn' : Connected (capEnds A B)
      (capSet false P ∪ capSet true Q ∪ capSet true (F \ Q)) := by
    apply connected_mono hconn
    intro j hj
    simp only [mem_union, mem_capSet, mem_sdiff] at hj ⊢
    tauto
  obtain ⟨l, hl, hcost⟩ := fixed_walk r L hcover hL (capEnds A B) e
    (ports_mem r L hL A B p q u v) U _ _ (fits_ports r L hfit) hconn'
  refine ⟨l, hl, fun c hc h0 ht => ?_⟩
  have h := hcost c hc h0 ht
  rw [sum_union (capSet_false_true_disjoint P Q), sum_capSet, sum_capSet, sum_capSet] at h
  exact h

private theorem repair_sum (F Q : Finset I) (w : I → ℝ) :
    (∑ i ∈ Q, w i) + (∑ i ∈ F \ Q, w i) + (∑ i ∈ Fᶜ \ Q, w i) =
      ∑ i, w i := by
  have hd : Disjoint (F \ Q) (Fᶜ \ Q) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_compl.mp (mem_sdiff.mp hj).1) (mem_sdiff.mp hi).1
  have hu : F \ Q ∪ Fᶜ \ Q = Qᶜ := by
    ext i
    simp only [mem_union, mem_sdiff, mem_compl]
    tauto
  rw [add_assoc, ← sum_union hd, hu, sum_add_sum_compl]

/-- The same three tours give the bound for each symmetric metric. -/
theorem three_fixed_tours
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length) (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (p q u v : I → Bool) (W T P Q F : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i)
    (hT : Wᶜ ⊆ T)
    (hP : ∀ f : I → ZMod 2,
      (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i)
    (hQ : ∀ f : I → ZMod 2,
      (∑ i ∈ Q, (f i + f (B i))) = ∑ i ∈ T, f i)
    (h₁ : Connected (capEnds A B) (capSet false P ∪ capSet true F ∪ capSet true Q))
    (h₂ : Connected (capEnds A B) (capSet false Pᶜ ∪ capSet true Fᶜ ∪ capSet true Q)) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * portValue r c L A B p q u v := by
  obtain ⟨U, Z, hpart, hfit₁, _, hfit₂, _, hfit₀, _⟩ :=
    boundary_options A B p q u v W T P Q hsw hstraight hT hP hQ
  have hconn : Connected (capEnds A B) (capSet false univ ∪ capSet true ∅) :=
    connected_mono (one_cap_connected A B false hcycleA) subset_union_left
  obtain ⟨l₀, hl₀, hb₀⟩ := fixed_choice r L hcover hL hfit₀ (connected_mono hconn subset_union_left)
  obtain ⟨l₁, hl₁, hb₁⟩ := fixed_choice r L hcover hL hfit₁ h₁
  obtain ⟨l₂, hl₂, hb₂⟩ := fixed_choice r L hcover hL hfit₂ h₂
  refine ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, fun c hc h0 ht => ?_⟩
  have h₀ := hb₀ c hc h0 ht
  have h₁' := hb₁ c hc h0 ht
  have h₂' := hb₂ c hc h0 ht
  simp only [ports, Bool.false_eq_true, if_false, if_true, empty_sdiff, sum_empty] at h₀ h₁' h₂'
  have ha := sum_add_sum_compl P (fun i => c (tip r L p i) (tip r L q (A i)))
  have hb := repair_sum F Q (fun i => c (tip r L u i) (tip r L v (B i)))
  have hL' := hpart (fun i => line c (L i))
  unfold portValue
  linarith only [h₀, h₁', h₂', ha, hb, hL']

#print axioms three_fixed_tours

end
end RailBridge
