import LinkCuts.Balance

/-!
# One proper coloring that splits all requests

At each block, select an even number of links with ends in one class.
No color occurs on more than half the selected links.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {A B : Finset V} {v : V} {a b : E} {z : V → Bool}

/-- Each selected end is in one class at this vertex. -/
def Request (g : E → V × V) (p : V → E → Bool) (v : V) (D : Finset E) : Prop :=
  D ⊆ star g v ∧ Even D.card ∧ ∀ a ∈ D, ∀ b ∈ D, p v a = p v b

/-- No color can cover more than half the selection. -/
def SplitList (k : E → Fin 4) (D : Finset E) : Prop :=
  ∀ c, D.card ≤ 2 * (D.filter fun e => k e ≠ c).card

omit [Fintype V] [Fintype E] in
theorem SplitList.ne (h : SplitList k {a,b}) : k a ≠ k b := by
  intro hk
  have he := h (k b)
  rw [show ({a,b} : Finset E).filter (fun e => k e ≠ k b) = ∅ by
    ext e
    simp
    rintro (rfl|rfl) <;> simp [hk],card_empty,mul_zero] at he
  exact not_le.mpr (card_pos.mpr (insert_nonempty a {b})) he

omit [Fintype I] [DecidableEq E] in
private theorem pin_class {p : E → V} (hp : ∀ e, e ∈ star g (p e))
    (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    {i : I} {e : E} (h : e ∈ star (Prod.map l l ∘ g) i) :
    z (p e) = z (pin g (block l i) e) ↔ l (p e) = i := by
  have hu := mem_border.mp (star_links g l i ▸ h : e ∈ border g (block l i))
  simp only [mem_block] at hu
  rcases (star_ends.mp (hp e)).2 with hw|hw <;> rw [← hw] <;>
    by_cases hy : l (g e).1 = i <;> by_cases hj : l (g e).2 = i <;>
      simp [pin,hy,hj,hz e,(hz e).symm] at hu ⊢

/-- The bipartition class of the end of a link in a specified block. -/
def portClass (g : E → V × V) (l : V → I) (z : V → Bool) (i : I) (e : E) :=
  z (pin g (block l i) e)

omit [Fintype V] [Fintype E] in
private theorem half_others {D F : Finset E} (hs : F ⊆ D) (hc : 2 * F.card = D.card)
    (hd : ∀ e ∈ F, ∀ a ∈ D \ F, k e ≠ k a) : SplitList k D := by
  intro c
  have he := card_sdiff_add_card_eq_card hs
  by_cases hh : ∃ a ∈ F, k a = c
  · obtain ⟨a,ha,rfl⟩ := hh
    have hu : D \ F ⊆ D.filter fun e => k e ≠ k a :=
      fun e h => mem_filter.mpr ⟨(mem_sdiff.mp h).1,(hd a ha _ h).symm⟩
    have := card_le_card hu
    omega
  have hu : F ⊆ D.filter fun e => k e ≠ c :=
    fun e h => mem_filter.mpr ⟨hs h,fun he => hh ⟨e,h,he⟩⟩
  have := card_le_card hu
  omega

omit [Fintype I] in
theorem request_coloring (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hj : ∀ i, Joins g univ (block l i)) {D : I → Finset E}
    (hr : ∀ i, Request (Prod.map l l ∘ g) (portClass g l z) i (D i)) :
    ∃ k, Proper g k ∧ ∀ i, SplitList k (D i) := by
  obtain ⟨p,hp,hb,hc⟩ := boundary_groups hg.degree (fun e h => hz e (congrArg z h))
    hj (fun i => (hr i).1) (fun i => (hr i).2.1)
  obtain ⟨k,hk,hf⟩ := FactorSwap.proper_refinement hg hz (tail_factor hg hz hp hb)
  refine ⟨k,hk,fun i => half_others (filter_subset _ _) (hc i) ?_⟩
  intro a ha b hb h
  obtain ⟨ha,hw⟩ := mem_filter.mp ha
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
  have he : z (p a) = z (p b) := by simpa using hf a b h
  have hd := (hr i).2.2 _ ha _ hb
  apply hn
  refine mem_filter.mpr ⟨hb,(pin_class hp hz ((hr i).1 hb)).mp ?_⟩
  exact he.symm.trans (((pin_class hp hz ((hr i).1 ha)).mpr hw).trans hd)

#print axioms request_coloring

end
end RailBridge.SixBlock
