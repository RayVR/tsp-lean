import ManyPairs.RateSearch
import ManyPairs.SearchJoin
import RegularGraphPoint

/-!
# A local price condition on quartic graphs with six edges across each proper cut

The edges of least price can form arbitrarily many components.
One such edge at each vertex suffices for a price ratio of three.
Two suffice for a price ratio of two.
-/

namespace RailBridge.Paired
open Finset Uniform FractionalCuts TSPRealTours
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- The cheap edges cover all vertices. The other prices can differ. -/
theorem local_price_walk (hn : 4 ≤ Fintype.card V)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (P : Finset E) (w : E → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ e ∈ P, w e = b) (hd : ∀ v, 1 ≤ (star g v ∩ P).card)
    (hw : ∀ e ∉ P, 2*b ≤ w e)
    (hcase : (∀ v, 2 ≤ (star g v ∩ P).card) ∨ ∀ e ∉ P, 3*b ≤ w e) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) ≤ 2 * ∑ e, w e := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnw (e) : 0 ≤ w e - b := by
    by_cases he : e ∈ P
    · rw [hp e he,sub_self]
    linarith only [hw e he,hb]
  obtain ⟨A,hPA,ha,hbalance⟩ := weighted_search_join hl hg h6 P hd (fun e => w e - b) hnw
  have hfinish (r : V) (H : Finset E) (a u : ℕ) (hh : H ⊆ Aᶜ)
      (hr : 2 ≤ (star g r ∩ A).card → star g r \ A ⊆ H)
      (ha0 : 0 < a) (hu : u ≤ a) (hu2 : a ≤ 2*u)
      (hdeg : 2*a ≤ 3*u ∨ ∀ v, 2 ≤ (star g v ∩ A).card)
      (hparam : (a = 2 ∧ u = 1 ∧ H ⊆ Aᶜ ∧ H.card ≤ 2) ∨
        (a = 3 ∧ u = 2 ∧ H = ∅ ∧ ∀ e ∉ A, 3*b ≤ w e)) :
      ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
        3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) ≤ 2 * ∑ e, w e := by
    obtain ⟨z,hi,ho,hz⟩ := rate_price_weights hPA hb w hp hw hbalance hparam
    obtain ⟨X,F,he,hc,hcst⟩ := atom_search_cost hn hg hl h6 A ha r H hh hr a u
      ha0 hu hu2 hdeg w z hb hi ho
    exact ⟨X,F,he,hc,by linarith only [hcst,hz]⟩
  by_cases hmid : ∀ v, 2 ≤ (star g v ∩ A).card
  · let r := Classical.arbitrary V
    have hh : star g r \ A ⊆ Aᶜ := fun _ he => mem_compl.mpr (mem_sdiff.mp he).2
    refine hfinish r _ 2 1 hh (fun _ => Subset.rfl) (by decide) (by decide)
      (by decide) (.inr hmid) (.inl ⟨rfl,rfl,hh,?_⟩)
    have hcard := card_sdiff_add_card_inter (star g r) A
    rw [hg.degree] at hcard
    have := hmid r
    omega
  obtain ⟨r,hr⟩ := not_forall.mp hmid
  have h3 := hcase.resolve_left (fun h => hr ((h r).trans (card_le_card (inter_subset_inter
    (Subset.refl _) hPA))))
  exact hfinish r ∅ 3 2 (empty_subset _) (fun h => (hr h).elim) (by decide) (by decide)
    (by decide) (.inl (by decide)) (.inr ⟨rfl,rfl,rfl,fun e he => h3 e (mt (fun h => hPA h) he)⟩)

#print axioms local_price_walk

/-- A local test on the prices gives a tour within four thirds of the half-edge point. -/
theorem local_price_tour (hn : 4 ≤ Fintype.card V)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    {c : V → V → ℝ} (o : V)
    (cs : ∀ i j, c i j = c j i) (cz : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k)
    (P : Finset E) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ e ∈ P, c (g e).1 (g e).2 = b) (hd : ∀ v, 1 ≤ (star g v ∩ P).card)
    (hw : ∀ e ∉ P, 2*b ≤ c (g e).1 (g e).2)
    (hcase : (∀ v, 2 ≤ (star g v ∩ P).card) ∨ ∀ e ∉ P, 3*b ≤ c (g e).1 (g e).2) :
    ∃ l, IsTour o l ∧ pathCost c o l o ≤ 4/3 * objective c (graphPoint 4 g) := by
  obtain ⟨X,F,he,hc,hcost⟩ :=
    local_price_walk hn hg hl h6 P (fun e => c (g e).1 (g e).2) hb hp hd hw hcase
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l,ht,hwalk⟩ := parity_completion_tour o he hc
  refine ⟨l,ht,?_⟩
  rw [graphPoint_cost 4 g c cs]
  push_cast
  linarith only [hcost,hwalk c cs cz ct]

#print axioms local_price_tour

end
end RailBridge.Paired
