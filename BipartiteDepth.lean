import PartnerMaps
import PartnerRule
import PinsOrder
import BipartiteRatio
import CubicRatio

/-!
# Depth connectors and metric bounds for bipartite blocks

Each bipartite pin system with `LongCuts` and more than one child has a root
permutation `σ` that gives `Connector (u ∘ σ) e`.
The lemmas `bipartite_colors` and `color_rule` give corner `0`.
The lemmas `exists_partner_maps` and `partner_rule` give corners `1` and `2`.
Thus no `BipartiteQuotient` has an `Obstruction`.
Each half-integral subtour point with only small blocks, cubic blocks, and
bipartite quotients obeys the metric tour bound.
-/

namespace CutParityLaw

open Finset FractionalCuts TSPRealTours

noncomputable section

section Connector

private theorem pinList_perm {I B : Type} [Fintype I] [Fintype B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (σ : Equiv.Perm (Fin 4)) :
    Function.Bijective (pinList (u ∘ σ) e) := by
  have heq : pinList (u ∘ σ) e =
      pinList u e ∘ Equiv.sumCongr σ (Equiv.refl (B × Bool)) := by
    funext x
    rcases x with j | ⟨b, s⟩
    · rfl
    · cases s <;> rfl
  rw [heq]
  exact hu.comp (Equiv.sumCongr σ (Equiv.refl (B × Bool))).bijective

private theorem outlet_perm {I B : Type} [Fintype B]
    (g : B → I × I) (a : Fin 4 → I) (σ : Equiv.Perm (Fin 4)) (z : I → Bool) :
    outlet g (a ∘ σ) z = outlet g a z := by
  unfold outlet
  congr 1
  exact Equiv.sum_comp σ fun j => (z (a j)).toNat

private theorem regularShore_perm {I B : Type} [Fintype B]
    {g : B → I × I} {a : Fin 4 → I}
    (hreg : RegularShore g a) (σ : Equiv.Perm (Fin 4)) :
    RegularShore g (a ∘ σ) :=
  ⟨hreg.loopless,
    fun v z hz => by rw [outlet_perm]; exact hreg.single v z hz,
    fun z hz => by rw [outlet_perm]; exact hreg.cut z hz⟩

private theorem longCuts_perm {I B : Type} [Fintype I] [Fintype B]
    {g : B → I × I} {a : Fin 4 → I}
    (hd : LongCuts g a) (σ : Equiv.Perm (Fin 4)) :
    LongCuts g (a ∘ σ) := fun z hz => by
  simpa only [outlet_perm] using hd z hz

/-- A bipartite pin system with `LongCuts` and more than one child has a root
permutation `σ` that gives `Connector (u ∘ σ) e`. -/
theorem bipartite_connector {I B : Type} [Fintype I] [Fintype B]
    [DecidableEq I] [DecidableEq B] [Nontrivial I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1) :
    ∃ σ : Equiv.Perm (Fin 4), Connector (u ∘ σ) e := by
  obtain ⟨σ, hσ0, hmaps⟩ := exists_partner_maps hu f hf he hd
  obtain ⟨hinj, h10⟩ := pins_order hu f hf he hd
  have huσ : Function.Bijective (pinList (u ∘ σ) e) := pinList_perm hu σ
  have hregσ : RegularShore (lower e) (Prod.fst ∘ (u ∘ σ)) := regularShore_perm hreg σ
  have hdσ : LongCuts (lower e) (Prod.fst ∘ (u ∘ σ)) := longCuts_perm hd σ
  have hinjσ : Function.Injective (Prod.fst ∘ (u ∘ σ)) := hinj.comp σ.injective
  have hv0 : ((u ∘ σ) 0).1 = (u 0).1 := by simp [hσ0]
  refine ⟨σ, fun k => ?_⟩
  fin_cases k
  · obtain ⟨κ, hκr, hκe⟩ := bipartite_colors huσ f (fun j => hf (σ j)) he
    exact color_rule huσ hregσ hdσ κ hκr hκe
  · obtain ⟨κ, q, hq, hbij, hr, hv, hκe⟩ := hmaps 1 (Or.inr rfl)
    simpa using partner_rule huσ hregσ hdσ hinjσ h10 (u 0).1 hv0 κ
      (1, false) q (Or.inr rfl) hq hbij hr hv hκe
  · obtain ⟨κ, q, hq, hbij, hr, hv, hκe⟩ := hmaps 0 (Or.inl rfl)
    simpa using partner_rule huσ hregσ hdσ hinjσ h10 (u 0).1 hv0 κ
      (0, false) q (Or.inl rfl) hq hbij hr hv hκe

end Connector

section Ratio

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- A `BipartiteQuotient` has no obstruction. -/
theorem bipartite_block_rule {T : Finset V} (P : Finpartition T)
    (hP : BipartiteQuotient x P)
    {B : Type} [Fintype B] (u : Fin 4 → P.parts × Fin 4)
    (e : B → (P.parts × Fin 4) × (P.parts × Fin 4))
    (hq : QuotientCuts x P u e) : ¬ Obstruction u e := by
  intro hobs
  letI : DecidableEq B := Classical.decEq B
  have h5 := hobs.five_children
  haveI : Nontrivial P.parts := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hd, f, hf, he⟩ := hP.ports u e hq hobs.incidence
  obtain ⟨σ, hconn⟩ := bipartite_connector hobs.incidence hobs.regular hd f hf he
  exact hobs.failure σ hconn

/-- A `BipartiteQuotient` with more than one part and valid port cuts has a
minimum of 25 parts. -/
theorem BipartiteQuotient.card_ge_25 {T : Finset V} {P : Finpartition T}
    (h : BipartiteQuotient x P) (h2 : 2 ≤ P.parts.card)
    {B : Type} [Fintype B] (u : Fin 4 → P.parts × Fin 4)
    (e : B → (P.parts × Fin 4) × (P.parts × Fin 4))
    (hq : QuotientCuts x P u e)
    (hu : Function.Bijective (pinList u e)) :
    25 ≤ P.parts.card := by
  haveI : Nontrivial P.parts :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  obtain ⟨hd, f, hf, he⟩ := h.ports u e hq hu
  simpa [Fintype.card_coe] using pins_card_ge_25 hu f hf he hd

/-- A tight quotient with `BipartiteQuotient` gives `Chosen`. -/
theorem Chosen.split_of_bipartite {T : Finset V} (P : Finpartition T)
    (hP : TightQuotient x P)
    (hchild : ∀ A ∈ P.parts, Chosen x A)
    (hb : BipartiteQuotient x P) :
    Chosen x T :=
  Chosen.split P hP hchild fun u e hq =>
    bipartite_block_rule P hb u e hq

/-- Small blocks, cubic blocks, and bipartite quotients give the metric tour
bound for each finite order. -/
theorem mixed_block_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hb : ∀ {T : Finset V} (P : Finpartition T), TightQuotient x P →
      P.parts.card ≤ 4 ∨ IsCubicBlock x P ∨ BipartiteQuotient x P)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x := by
  haveI : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hcompl : ({r} : Finset V)ᶜ = ∅ := by
      ext w
      simp [Subsingleton.elim w r]
    have hd := hx.degree_two r
    simp [degree, cutWeight, crossWeight, hcompl] at hd
  refine quotient_ratio hx hh ?_ r c hsym hz ht
  intro T P hP B _ u e hq
  rcases hb P hP with hsmall | hcub | hbip
  · exact line_block_rule P (Or.inl hsmall) u e hq
  · exact line_block_rule P (Or.inr hcub.isLineBlock) u e hq
  · exact bipartite_block_rule P hbip u e hq

end Ratio

#print axioms bipartite_connector
#print axioms bipartite_block_rule
#print axioms BipartiteQuotient.card_ge_25
#print axioms Chosen.split_of_bipartite
#print axioms mixed_block_ratio

end
end CutParityLaw
