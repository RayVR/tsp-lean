import ManyPairs.StarGroups
import ManyPairs.StarLaw
import ManyPairs.StarPrices
import ManyPairs.VertexWalk

/-!
# A common list of walks for vertex prices
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r v : V} {F U A : Finset V} {D : Finset E}

variable [Fintype V] [Nontrivial V]

/-- One list works for all prices with a common maximum outside the selected set. -/
theorem star_price_law (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (hs : SeparateNeighbors g F) (hF : ∀ v ∈ F, (star g v).card = 4) :
    ∃ q : ℕ, 0 < q ∧ ∃ X R : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧ (∀ i, Connected g (X i ∪ R i)) ∧
      ∀ (b : ℝ) (p : V → ℝ), 0 ≤ b → (∀ v, p v ≤ b) → (∀ v ∉ F, p v = b) →
      let w := fun e => p (g e).1 + p (g e).2
      (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R i, w e)) ≤
        (q : ℝ) * (2 * (∑ e, w e) - 4 * b) := by
  obtain ⟨_,L,h,hL⟩ := star_search hl hc hs hF
  obtain ⟨D,hd,hr,hm,q,hq,X,he,hh,hf⟩ := h.star_law hl hc F hF hL
  refine ⟨q,hq,X,(fun i => singles L \ X i),he,hh,?_⟩
  intro b p hb hp hout w
  rw [search_price hd w (fun e _ => hf e)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have := star_price_reserve hr hm p hb hp hout hl
  unfold w
  linarith only [this]

#print axioms star_price_law

/-- The same list gives the bound on each set that contains the other vertices. -/
theorem star_degree_law (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : SeparateNeighbors g F) :
    ∃ q : ℕ, 0 < q ∧ ∃ m : Fin (3*q) → E → ℕ,
      (∀ i, Connected g (univ.filter fun e => 0 < m i e)) ∧
      (∀ i v, Even (∑ e ∈ star g v, m i e)) ∧
      ∀ S : Finset V, Fᶜ ⊆ S →
      (∑ i, ∑ v ∈ S, ∑ e ∈ star g v, m i e) + 4*q ≤ 8 * S.card * q := by
  obtain ⟨q,hq,X,R,he,hh,hc⟩ := star_price_law hl hg.cuts hs (fun v _ => hg.degree v)
  choose m hm hp hcost using fun i => walk_multiplicities (he i) (hh i)
  refine ⟨q,hq,m,hm,hp,fun S hS => ?_⟩
  let p (i : V) : ℝ := if i ∈ S then 1 else 0
  let w (e : E) := p (g e).1 + p (g e).2
  have ht : ∑ e, w e = 4 * (S.card : ℝ) := binary_price_total hg hl S
  have hb := hc 1 p zero_le_one (fun _ => by unfold p; split <;> norm_num) (fun v hv => by
    simp [p,hS (mem_compl.mpr hv)])
  change (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R i, w e)) ≤
    (q : ℝ) * (2 * (∑ e, w e) - 4 * 1) at hb
  rw [ht] at hb
  have hrow (i) : ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R i, w e) =
      ∑ v ∈ S, ((∑ e ∈ star g v, m i e : ℕ) : ℝ) := by
    rw [← hcost i w]
    unfold w
    rw [price_visits hl (m i) p]
    simp only [p,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [hrow] at hb
  have h' : (∑ i, ∑ v ∈ S, ((∑ e ∈ star g v, m i e : ℕ) : ℝ)) + 4*q ≤
      8 * (S.card : ℝ) * q := by linarith only [hb]
  exact_mod_cast h'

#print axioms star_degree_law

end
end RailBridge.Paired
