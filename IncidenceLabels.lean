import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-!
# Incidence labels for graphs with maximum degree five

Each vertex has a set of five labels.
An edge gives its two endpoints the same label. All other labels are private.
-/

namespace SparseEmbedding

/-- Each vertex has five labels. Two distinct vertices share one label if and only if they are adjacent. -/
theorem labels {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ v, G.degree v ≤ 5) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (S : V → Finset L),
      Fintype.card L ≤ (Fintype.card V + 5)^2 ∧ (∀ v, (S v).card = 5) ∧
      ∀ u v, u ≠ v → ((S u ∩ S v).card = if G.Adj u v then 1 else 0) := by
  classical
  let L := Sym2 V ⊕ (V × Fin 5)
  let edgeLabels (v : V) : Finset L :=
    (G.neighborFinset v).image (fun w => Sum.inl s(v, w))
  let privLabels (v : V) : Finset L :=
    (Finset.univ : Finset (Fin (5 - G.degree v))).image
      (fun i => Sum.inr (v, Fin.castLE (Nat.sub_le 5 (G.degree v)) i))
  let S (v : V) : Finset L := edgeLabels v ∪ privLabels v
  refine ⟨L, inferInstance, inferInstance, S, ?_, ?_, ?_⟩
  · have hcard : Fintype.card L = Nat.choose (Fintype.card V + 1) 2 + Fintype.card V * 5 := by
      simp [L, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Sym2.card]
    rw [hcard, Nat.choose_two_right, Nat.add_sub_cancel]
    have hdiv : (Fintype.card V + 1) * Fintype.card V / 2 ≤ (Fintype.card V + 1) * Fintype.card V :=
      Nat.div_le_self _ _
    nlinarith
  · intro v
    have hdisj : Disjoint (edgeLabels v) (privLabels v) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨i, _, hi⟩
      exact Sum.inr_ne_inl hi
    have hinjEdge : Function.Injective (fun w : V => (Sum.inl s(v, w) : L)) := by
      intro w₁ w₂ h
      have hs : s(v, w₁) = s(v, w₂) := Sum.inl.inj h
      rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hinjPriv : Function.Injective
        (fun i : Fin (5 - G.degree v) =>
          (Sum.inr (v, Fin.castLE (Nat.sub_le 5 (G.degree v)) i) : L)) := by
      intro i₁ i₂ h
      have hp : Fin.castLE (Nat.sub_le 5 (G.degree v)) i₁ =
          Fin.castLE (Nat.sub_le 5 (G.degree v)) i₂ :=
        congrArg Prod.snd (Sum.inr.inj h)
      exact Fin.castLE_injective _ hp
    rw [Finset.card_union_of_disjoint hdisj]
    have hedge : (edgeLabels v).card = G.degree v := by
      rw [Finset.card_image_of_injective _ hinjEdge, G.card_neighborFinset_eq_degree]
    have hpriv : (privLabels v).card = 5 - G.degree v := by
      rw [Finset.card_image_of_injective _ hinjPriv, Finset.card_univ, Fintype.card_fin]
    rw [hedge, hpriv]
    have hv := hG v
    omega
  · intro u v huv
    have hmem : ∀ x, x ∈ S u ∩ S v ↔ G.Adj u v ∧ x = Sum.inl s(u, v) := by
      intro x
      constructor
      · intro hx
        rw [Finset.mem_inter] at hx
        rcases hx with ⟨hxu, hxv⟩
        rw [Finset.mem_union] at hxu hxv
        rcases hxu with hxu | hxu
        · rcases Finset.mem_image.mp hxu with ⟨w, hw, rfl⟩
          rcases hxv with hxv | hxv
          · rcases Finset.mem_image.mp hxv with ⟨z, hz, hsz⟩
            have hs : s(v, z) = s(u, w) := Sum.inl.inj hsz
            rcases Sym2.eq_iff.mp hs with ⟨hvu, _⟩ | ⟨rfl, _⟩
            · exact (huv hvu.symm).elim
            · exact ⟨(G.mem_neighborFinset u v).mp hw, rfl⟩
          · rcases Finset.mem_image.mp hxv with ⟨i, _, hi⟩
            exact (Sum.inr_ne_inl hi).elim
        · rcases Finset.mem_image.mp hxu with ⟨i, _, rfl⟩
          rcases hxv with hxv | hxv
          · rcases Finset.mem_image.mp hxv with ⟨z, _, hz⟩
            exact (Sum.inl_ne_inr hz).elim
          · rcases Finset.mem_image.mp hxv with ⟨j, _, hj⟩
            have hvu : v = u := congrArg Prod.fst (Sum.inr.inj hj)
            exact (huv hvu.symm).elim
      · rintro ⟨hadj, rfl⟩
        rw [Finset.mem_inter]
        constructor
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj, rfl⟩)
        · refine Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr (G.symm hadj), ?_⟩)
          exact congrArg Sum.inl (Sym2.eq_swap)
    split_ifs with hadj
    · have hinter : S u ∩ S v = {Sum.inl s(u, v)} := by
        ext x
        simp [hmem, hadj]
      rw [hinter, Finset.card_singleton]
    · have hinter : S u ∩ S v = ∅ := by
        ext x
        simp [hmem, hadj]
      rw [hinter, Finset.card_empty]

#print axioms labels

end SparseEmbedding
