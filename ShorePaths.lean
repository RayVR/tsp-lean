import MarkerPorts

/-!
# Replacement of two markers by three cities

The labels identify the exposed endpoints of the exterior paths.
The new labels give the initial vertex set and preserve each exterior edge.
-/

namespace FractionalCuts
open Finset TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem card_two_markers (S : Finset V) :
    Fintype.card (Fin 2 ⊕ {v // v ∉ S}) = 2 + Sᶜ.card := by
  rw [Fintype.card_sum,Fintype.card_fin,card_compl,Fintype.card_subtype_compl (· ∈ S),
    Fintype.card_coe]

private theorem restore_names (S : Finset V) (hs : S.card = 3)
    (g : Fin 3 ≃ ↥S) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ e : Option (Fin 2 ⊕ {v // v ∉ S}) ≃ V,
      e (some (.inl 0)) = g i ∧ e (some (.inl 1)) = g j ∧ e none = g k ∧
        ∀ a, e (some (.inr a)) = a.1 := by
  let f : Option (Fin 2 ⊕ {v // v ∉ S}) → V
    | none => g k
    | some (.inl p) => if p = 0 then g i else g j
    | some (.inr a) => a.1
  have hsur : Function.Surjective f := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨l,hl⟩ := g.surjective ⟨v,hv⟩
      have h : l = i ∨ l = j ∨ l = k := by omega
      rcases h with rfl|rfl|rfl
      · exact ⟨some (.inl 0),congrArg Subtype.val hl⟩
      · exact ⟨some (.inl 1),congrArg Subtype.val hl⟩
      · exact ⟨none,congrArg Subtype.val hl⟩
    exact ⟨some (.inr ⟨v,hv⟩),rfl⟩
  have hcard : Fintype.card (Option (Fin 2 ⊕ {v // v ∉ S})) = Fintype.card V := by
    rw [Fintype.card_option,card_two_markers]
    have := card_add_card_compl S
    omega
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsur,hcard⟩),rfl,rfl,rfl,fun a => rfl⟩

/-- Each valid assignment to the four ends gives a tour on the initial cities. -/
theorem point_of_labeled_ends (r : V) (S : Finset V) (hs : S.card = 3) (hc : 2 ≤ Sᶜ.card)
    (g : Fin 3 ≃ ↥S) {P : Equiv.Perm (Fin 2 ⊕ {v // v ∉ S})}
    (hp : P.IsCycleOn Set.univ)
    (f : Fin 4 → Fin 3) (hx : f 0 ≠ f 1) (hy : f 2 ≠ f 3) (hf : Function.Surjective f) :
    ∃ z ∈ points r,
      (∀ a b : {v // v ∉ S}, z a b = (permEdge P (.inr a) (.inr b) : ℝ)) ∧
      ∀ (l : Fin 3) (a : {v // v ∉ S}),
        z (g l) a = (labeledEnds P (.inl 0) (.inl 1) f l (.inr a) : ℝ) := by
  have hn : 3 ≤ Fintype.card V := hs ▸ card_le_univ S
  have hn' : 3 ≤ Fintype.card (Fin 2 ⊕ {v // v ∉ S}) := by rw [card_two_markers]; omega
  have hab : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ {v // v ∉ S}) ≠ .inl 1 := by simp
  obtain ⟨Q,i,j,k,hij,hik,hjk,hQ,ho,hc⟩ := restore_labeled_ends hn' hp hab f hx hy hf
  obtain ⟨e,h0,h1,h2,he⟩ := restore_names S hs g hij hik hjk
  let z := fun a b => (permEdge (e.permCongr Q) a b : ℝ)
  have hz (a b) : z (e a) (e b) = (permEdge Q a b : ℝ) := by
    unfold z
    rw [permEdge_relabel]
  refine ⟨z,(point_iff_cycle hn).mpr ⟨_,cycle_relabel hQ e,fun _ _ => rfl⟩,?_,?_⟩
  · intro a b
    rw [← he a,← he b,hz,ho _ _ (by simp) (by simp) (by simp) (by simp)]
  intro l a
  obtain ⟨hi,hj,hk⟩ := hc (.inr a) (by simp) (by simp)
  rw [← he a]
  rcases show l = i ∨ l = j ∨ l = k from by omega with h|h|h
  · rw [h,← h0,hz,hi]
  · rw [h,← h1,hz,hj]
  · rw [h,← h2,hz,hk]

#print axioms point_of_labeled_ends
end
end FractionalCuts
