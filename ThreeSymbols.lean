import FactorRank
import FreeColors
import MixedOverlap
import PairCuts
import ProperRank
import SplitFlow

/-!
# A second flow with connected triples of symbols

Select a two-factor. Two sets of edges of each value connect the components
of the opposite factor. A fifth set connects the graph with two split vertices.
Use this set to correct parity and keep the four connections.
-/

namespace RailBridge.Binary
open Finset Paired

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : E → ZMod 2} {s t : V}

/-- The vertex split prescribes the overlap at two vertices. Each cut has two different symbols. -/
theorem three_symbols (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hxcut : ∀ u w, OnParts g x 0 u → OnParts g x 1 w →
      (∀ v, u v = w v) ∨ 4 ≤ (univ.filter fun v => u v ≠ w v).card)
    (hst : s ≠ t) :
    ∃ y, Flow g y ∧ overlap g x y s = 1 ∧ overlap g x y t = 0 ∧
      ∀ a b : ZMod 2, Connected g (univ.filter fun e => x e ≠ a ∨ y e ≠ b) := by
  letI : Nonempty V := ⟨s⟩
  have hall := connected_of_four_cuts hg.cuts
  have hh := split_connected hg hxcut s t hst
  let S (a : ZMod 2) := univ.filter fun e => x e = a
  have hr (P : Finset E) : 2 * (repairRank g (S 0) P + repairRank g (S 1) P) +
      repairRank (splitEnds g x s t) ∅ P ≤ P.card := by
    have hf := two_factor_rank g x hg hxcut P
    change 2 * (repairRank g (S 0) P + repairRank g (S 1) P) +
      ((Uniform.clusters g Pᶜ univ).parts.filter fun A => A.card = 1).card ≤ 2 * repairRank g ∅ P at hf
    by_cases hp : 0 < repairRank g ∅ P
    · have := repairRank_cut_bound g hg h6 hn P hp
      have := split_repairRank hg hxcut s t hst P
      omega
    have hle : repairRank (splitEnds g x s t) ∅ P ≤ P.card := by
      simpa using repair_rank_le hh (s := ∅) (F := univ) (by simpa using hh) P
    omega
  obtain ⟨D,hD,y₀,hy₀⟩ := free_colors hall hh S hr
  obtain ⟨y,hy,hyf,hs,ht⟩ := split_flow s t hst hD y₀
  refine ⟨y,hyf,hs,ht,fun a b => ?_⟩
  apply connected_mono (hy₀ y hy (1 + a) (1 + b))
  intro e he
  have hadd : ∀ i j : ZMod 2, i = 1 + j → i ≠ j := by decide
  rcases mem_union.mp he with he | he
  · exact mem_filter.mpr ⟨mem_univ _,.inl (hadd _ _ (mem_filter.mp he).2)⟩
  · exact mem_filter.mpr ⟨mem_univ _,.inr (hadd _ _ (mem_filter.mp he).2)⟩

/-- The result holds for each two-factor. The graph need not be bipartite. -/
theorem three_symbols_of_mixed (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ u v, u ≠ v → (star g u ∩ star g v).card ≤ 1)
    (ht : ∀ u v w, u ≠ v → u ≠ w → v ≠ w →
      (star g u ∩ star g v).Nonempty → (star g u ∩ star g w).Nonempty →
      Disjoint (star g v) (star g w))
    (hc : ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, Disjoint (star g a) (star g b)) → 4 ≤ (A ∪ B)ᶜ.card)
    (hx : ∀ v a, ((star g v).filter fun e => x e = a).card = 2)
    (hst : s ≠ t) :
    ∃ y, Flow g y ∧ overlap g x y s = 1 ∧ overlap g x y t = 0 ∧
      ∀ a b : ZMod 2, Connected g (univ.filter fun e => x e ≠ a ∨ y e ≠ b) :=
  three_symbols hg h6 hn (fun _ _ hu hw =>
    hu.disagreement_of_mixed (fun _ => four_mixed hg hl hs ht hc) hx hw) hst

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem cross_symbols {y : E → ZMod 2}
    (hc : ∀ a b : ZMod 2, Connected g (univ.filter fun e => x e ≠ a ∨ y e ≠ b)) :
    ∀ f : V → Bool, PathSubtour.Nonconstant f →
      ∃ e d, f (g e).1 ≠ f (g e).2 ∧ f (g d).1 ≠ f (g d).2 ∧
        (decide (x e = 1) ≠ decide (x d = 1) ∨ decide (y e = 1) ≠ decide (y d = 1)) := by
  intro f hf
  obtain ⟨u,v,huv⟩ := hf
  have hit (a c : ZMod 2) : ∃ e, f (g e).1 ≠ f (g e).2 ∧ (x e ≠ a ∨ y e ≠ c) := by
    by_contra! hn
    apply huv
    apply hc a c f
    intro e he
    by_contra he'
    exact (mem_filter.mp he).2.elim (not_not.mpr (hn e he').1) (not_not.mpr (hn e he').2)
  obtain ⟨e, he, _⟩ := hit 0 0
  obtain ⟨d, hd, h⟩ := hit (x e) (y e)
  have hbit : ∀ a c : ZMod 2, c ≠ a → decide (a = 1) ≠ decide (c = 1) := by decide
  exact ⟨e,d,he,hd,h.imp (hbit _ _) (hbit _ _)⟩

/-- In a bipartite atom, all marks can have different bits in the first factor. -/
theorem bipartite_pair_connected (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card V) (b : V → Bool) (hb : ∀ e, b (g e).1 ≠ b (g e).2)
    (hst : s ≠ t) (A B : V → E)
    (hm : ∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) :
    ∃ X, LocalTriple g s t A B X ∧
      ∀ i j : Fin 3 × Bool, i ≠ j → Connected g (color (X i.1) i.2 ∪ color (X j.1) j.2) := by
  obtain ⟨x,hx,hsep,hdeg⟩ := bipartite_marks hg b hb A B hm
  obtain ⟨y,hy,hs,ht,hc⟩ := three_symbols (x := x) hg h6 hn
    (fun _ _ hu hw => hu.disagreement_four hg h6 hn ⟨b,hb⟩ hdeg hw) hst
  have hr : RealizesMarks g x y (overlap g x y) := hy.realizes_overlap
  have ht' := (hr.local_rows hg hx (A := A) (B := B) (fun v => .inl (hsep v)) hs ht).1
  refine ⟨(fun i e => decide (triple x y i e = 1)), ht', ?_⟩
  exact (pair_connected_iff (g := g) (X := fun i e => decide (triple x y i e = 1))
    ht'.xor_eq).mpr (cross_symbols hc)

#print axioms three_symbols
#print axioms three_symbols_of_mixed
#print axioms bipartite_pair_connected

end
end RailBridge.Binary
