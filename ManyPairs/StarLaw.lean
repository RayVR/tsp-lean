import ManyPairs.Length

/-!
# Search rows with a local star limit

Two search links at each specified vertex limit the low-frequency edges in its star.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r : V} {L : Finset (SearchGroup V E)}

/-- Give search rows whose low-frequency set uses at most two edges at each specified vertex. -/
theorem SearchGroups.star_law [Nontrivial V]
    (h : SearchGroups g r (univ.erase r) L)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (F : Finset V) (hd : ∀ v ∈ F, (star g v).card = 4)
    (hs : ∀ v ∈ F, ∃ c ∈ L, ∃ d ∈ L, c ≠ d ∧
      c.link ∈ star g v ∧ d.link ∈ star g v ∧ c.edges.card = 1) :
    ∃ D : Finset E, Disjoint (singles L) D ∧
      2 * (singles L).card + 2 ≤ D.card ∧
      (∀ v ∈ F, (D ∩ star g v).card ≤ 2 * (singles L ∩ star g v).card) ∧
      ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
        (∀ i, EvenState g (X i)) ∧
        (∀ i, Connected g (X i ∪ (singles L \ X i))) ∧
        ∀ e, (∑ i, if e ∈ X i then 1 else 0) =
          q * (if e ∈ D then 1 else 2) := by
  obtain ⟨D,hD⟩ := h.low_many
  have hdegree (v : V) : 4 ≤ (star g v).card := star_lower hc v
  have hdefect : (∑ v ∈ univ.erase r, (4 - (star g v).card)) = 0 := by
    apply sum_eq_zero
    intro v _
    exact Nat.sub_eq_zero_of_le (hdegree v)
  have hreserve := h.reserve hl (fun v ↦ (by
    exact (show 2 ≤ 4 by decide).trans (hdegree v))) hD
  rw [hdefect,add_zero] at hreserve
  have hdisjoint : Disjoint (singles L) D := high_single hD
  have hlocal (v : V) (hv : v ∈ F) :
      (D ∩ star g v).card ≤ 2 * (singles L ∩ star g v).card := by
    obtain ⟨c,hcL,d,hdL,hcd,hcv,hdv,hcone⟩ := hs v hv
    have hclink : c.link ∈ c.edges := (h.incident c hcL).1
    have hdlink : d.link ∈ d.edges := (h.incident d hdL).1
    have hlinks : c.link ≠ d.link := by
      intro heq
      exact disjoint_left.mp (h.blocks hcL hdL hcd) hclink (heq ▸ hdlink)
    have hpair : {c.link,d.link} ⊆ star g v := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hcv,hdv⟩
    have hremain : (star g v \ {c.link,d.link}).card = 2 := by
      rw [card_sdiff hpair,hd v hv,card_pair hlinks]
    have hsub : D ∩ star g v ⊆ star g v \ {c.link,d.link} := by
      intro e he
      obtain ⟨heD,hev⟩ := mem_inter.mp he
      refine mem_sdiff.mpr ⟨hev,?_⟩
      rw [mem_insert,mem_singleton]
      intro helink
      rcases helink with rfl|rfl
      · exact (hD c hcL).1 heD
      · exact (hD d hdL).1 heD
    have hDstar : (D ∩ star g v).card ≤ 2 :=
      (card_le_card hsub).trans_eq hremain
    have hsingle : c.link ∈ singles L := by
      refine mem_biUnion.mpr ⟨c,hcL,?_⟩
      simp [hcone,hclink]
    have hone : 1 ≤ (singles L ∩ star g v).card := by
      exact card_pos.mpr ⟨c.link,mem_inter.mpr ⟨hsingle,hcv⟩⟩
    omega
  have hsmall (f : V → Bool)
      (hn : (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2).Nonempty)
      (hk : (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2).card ≤ 3) : False := by
    obtain ⟨e,he⟩ := hn
    have hcross := (mem_filter.mp he).2
    have hcut := hc f ⟨(g e).1,(g e).2,hcross⟩
    have heq : boundary g f =
        (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2).card := by
      simp only [boundary,card_filter,ne_eq,jump,ite_not]
    omega
  obtain ⟨q,hq,X,heven,hconnect,hfreq⟩ := h.many_rows hl
    (fun f hn ↦ (by have := hc f hn; omega)) hD (Subset.refl D)
    (by
      intro f hf e _
      by_contra! hcross
      exact hsmall f ⟨e,mem_filter.mpr ⟨mem_univ _,hcross⟩⟩ (by
        have heq : (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2).card = boundary g f := by
          simp only [boundary,card_filter,ne_eq,jump,ite_not]
        rw [heq,hf]
        decide))
    (by
      intro c _ _ M _ hM f hf
      apply hsmall f
      · have hMn : M.Nonempty :=
          card_pos.mp (show 0 < M.card by rw [hM]; decide)
        exact hf.symm ▸ hMn
      · calc
          (univ.filter fun e ↦ f (g e).1 ≠ f (g e).2).card = M.card := congrArg card hf
          _ = 2 := hM
          _ ≤ 3 := by decide)
    (by
      intro c _ _ M _ hM e _ heM f hf
      apply hsmall f
      · rw [hf]
        exact ⟨e,mem_insert_self e M⟩
      · rw [hf,card_insert_of_not_mem heM,hM])
  exact ⟨D,hdisjoint,hreserve,hlocal,q,hq,X,heven,hconnect,hfreq⟩

#print axioms SearchGroups.star_law

end
end RailBridge.Paired
