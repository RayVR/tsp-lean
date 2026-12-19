import SquarePacking

/-!
# Two disjoint sets of edges suffice for connectivity

Contract a specified set of edges. If each remaining cut has size four or more,
two complementary sets can each connect all components.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] [Nonempty V] [DecidableEq E] in
private theorem four_cut_connected (g : E → V × V) (S : Finset E)
    (h4 : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      (∀ e ∈ S, f (g e).1 = f (g e).2) →
      4 ≤ (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2).card) :
    Connected g univ := by
  intro f hf u v
  by_contra huv
  have hcut := h4 f ⟨u,v,huv⟩ (fun e he ↦ hf e (mem_univ e))
  simp [fun e ↦ hf e (mem_univ e)] at hcut

private theorem double_repair_rank (g : E → V × V) (S : Finset E)
    (h4 : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      (∀ e ∈ S, f (g e).1 = f (g e).2) →
      4 ≤ (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2).card) :
    ∀ P, 2 * repairRank g S P ≤ P.card := by
  have hall := four_cut_connected g S h4
  intro P
  obtain ⟨f, hf, hr⟩ := repair_rank_labels hall S P
  by_cases hone : (univ.image f).card ≤ 1
  · omega
  have hsub : (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2) ⊆ P := by
    intro e he
    exact Classical.byContradiction fun hn ↦ (mem_filter.mp he).2 (hf e (Or.inr hn))
  have hcard := card_le_card hsub
  have hpart := partition_edges g f 4 (fun _ ↦ 0) (by
    intro j hj hother
    obtain ⟨u, hu, hfu⟩ := mem_image.mp hj
    obtain ⟨v, hfv⟩ := hother
    have hnon : ∃ u v, decide (f u = j) ≠ decide (f v = j) := by
      exact ⟨u,v,by simp [hfu,hfv]⟩
    have hS (e : E) (he : e ∈ S) :
        decide (f (g e).1 = j) = decide (f (g e).2 = j) := by
      rw [hf e (Or.inl he)]
    simpa [hS] using h4 (fun z ↦ decide (f z = j)) hnon hS) (by omega)
  simp only [sum_const_zero, add_zero] at hpart
  rw [← hr]
  omega

/-- A four-edge cut condition gives two complementary connected repairs. -/
theorem double_repair (g : E → V × V) (S : Finset E)
    (h4 : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
      (∀ e ∈ S, f (g e).1 = f (g e).2) →
      4 ≤ (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2).card) :
    ∃ F : Finset E, Connected g (S ∪ F) ∧ Connected g (S ∪ Fᶜ) := by
  have hall := four_cut_connected g S h4
  obtain ⟨F, hF, huse⟩ := repair_pack
    (g := fun _ : Bool ↦ g) (S := fun _ ↦ S) (b := fun _ ↦ 1)
    (fun _ ↦ hall) (fun P ↦ by
      have hr := double_repair_rank g S h4 P
      simpa [Nat.mul_comm] using hr)
  refine ⟨F false, hF false, ?_⟩
  apply connected_mono (hF true)
  intro e he
  rcases mem_union.mp he with he | he
  · exact mem_union_left _ he
  · apply mem_union_right
    simp only [mem_compl]
    intro hefalse
    have hf := huse e
    have htwo : 2 ≤ ∑ i : Bool, if e ∈ F i then 1 else 0 := by
      rw [Fintype.sum_bool]
      simp [he, hefalse]
    omega

/-- Two complementary choices repair matched rails and fixed cap edges. -/
theorem matched_rail_double_repair {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] (R : Equiv.Perm (I × Bool)) (D : Finset I)
    (h4 : ∀ f : I × Bool → Bool, (∃ p q, f p ≠ f q) →
      (∀ p, f p = f (R p)) →
      (∀ i, i ∉ D → f (i,false) = f (i,true)) →
      4 ≤ (univ.filter fun i ↦ f (i,false) ≠ f (i,true)).card) :
    ∃ a : I → Bool, ∀ b (f : I × Bool → Bool),
      (∀ p, f p = f (R p)) →
      (∀ i, i ∉ D → f (i,false) = f (i,true)) →
      (∀ i, a i ≠ b → f (i,false) = f (i,true)) →
      ∀ p q, f p = f q := by
  classical
  let edge : I ⊕ (I × Bool) → (I × Bool) × (I × Bool)
    | .inl i => ((i,false),(i,true))
    | .inr p => (p,R p)
  let S : Finset (I ⊕ (I × Bool)) :=
    univ.filter fun e ↦ match e with
      | .inl i => i ∉ D
      | .inr _ => True
  have hedge (f : I × Bool → Bool)
      (hR : ∀ p, f p = f (R p))
      (hD : ∀ i, i ∉ D → f (i,false) = f (i,true)) :
      ∀ e ∈ S, f (edge e).1 = f (edge e).2 := by
    intro e he
    cases e with
    | inl i =>
        simp only [S, mem_filter, mem_univ, true_and] at he
        exact hD i he
    | inr p => exact hR p
  have hcut (f : I × Bool → Bool) (hf : ∃ p q, f p ≠ f q)
      (hs : ∀ e ∈ S, f (edge e).1 = f (edge e).2) :
      4 ≤ (univ.filter fun e ↦ f (edge e).1 ≠ f (edge e).2).card := by
    have hR (p : I × Bool) : f p = f (R p) := hs (.inr p) (by simp [S])
    have hD (i : I) (hi : i ∉ D) : f (i,false) = f (i,true) :=
      hs (.inl i) (by simp [S, hi])
    have hbase := h4 f hf hR hD
    have heq : (univ.filter fun e ↦ f (edge e).1 ≠ f (edge e).2) =
        (univ.filter fun i ↦ f (i,false) ≠ f (i,true)).image Sum.inl := by
      ext e
      cases e with
      | inl i => simp [edge]
      | inr p => simp [edge, hR p]
    rw [heq, card_image_of_injective _ Sum.inl_injective]
    exact hbase
  obtain ⟨F, hF, hFc⟩ := double_repair edge S hcut
  let a : I → Bool := fun i ↦ decide (.inl i ∈ F)
  refine ⟨a, fun b f hR hD ha p q ↦ ?_⟩
  cases b with
  | false =>
      apply hF f _ p q
      intro e he
      rcases mem_union.mp he with he | he
      · exact hedge f hR hD e he
      · cases e with
        | inl i =>
            apply ha i
            simp [a, he]
        | inr z => exact hR z
  | true =>
      apply hFc f _ p q
      intro e he
      rcases mem_union.mp he with he | he
      · exact hedge f hR hD e he
      · cases e with
        | inl i =>
            apply ha i
            simp [a] at he ⊢
            exact he
        | inr z => exact hR z

#print axioms double_repair
#print axioms matched_rail_double_repair

end

end RailBridge
