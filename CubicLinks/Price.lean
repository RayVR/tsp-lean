import CubicLinks.Outside
import PartitionCharge

/-!
# The price of one row from a set of edges

For a cut bound of 2t, the set pays for t copies of the row.
It can spare t edges. Each vertex of D uses one of these reserves.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {D : Finset V} {j : Fin 3} {i : I} {e : E} {a : Fin 4}

variable {X H : Finset E} {t : ℕ}

omit [Fintype I] in
private theorem charges (hc : ∀ u : V → Bool, PathSubtour.Nonconstant u →
    (∀ e ∈ X, u (g e).1 = u (g e).2) →
    2 * t ≤ (H ∩ changes g u).card +
      ∑ v ∈ univ.filter (fun v => u v), if v ∈ D then 2 else 0)
    (f : V → V) (hf : ∀ e ∈ X, f (g e).1 = f (g e).2)
    (hn : 1 < (univ.image f).card) :
    t * (univ.image f).card ≤ (H ∩ changes g f).card + D.card := by
  let d (e) := if e ∈ H then g e else ((g e).1,(g e).1)
  have he {Y : Type} [DecidableEq Y] (p : V → Y) : changes d p = H ∩ changes g p := by
    ext e
    by_cases h : e ∈ H <;> simp [changes,d,h]
  let a (v) := if v ∈ D then 2 else (0 : ℕ)
  have ha : ∑ v, a v = D.card * 2 := by simp [a,← sum_filter]
  have hh := partition_edges d f (2 * t) a (by
    intro y hy hy'
    obtain ⟨v,_,hv⟩ := mem_image.mp hy
    obtain ⟨w,hw⟩ := hy'
    let u (x) := decide (f x = y)
    have hu : PathSubtour.Nonconstant u := ⟨v,w,by simp [u,hv,hw]⟩
    have ht := hc u hu fun e he => by simp only [u,hf e he]
    rw [← he u] at ht
    simpa only [changes,a,u,decide_eq_true_eq] using ht) hn
  rw [ha,mul_assoc] at hh
  rw [← he f]
  unfold changes
  omega

omit [Fintype I] in
theorem price_of_width [Nonempty V] (hg : Connected g univ)
    (hc : ∀ u : V → Bool, PathSubtour.Nonconstant u → (∀ e ∈ X, u (g e).1 = u (g e).2) →
      2 * t ≤ (H ∩ changes g u).card +
        ∑ v ∈ univ.filter (fun v => u v), if v ∈ D then 2 else 0)
    (hz : (H ∩ Z).card + D.card ≤ t) (P : Finset E) :
    t * repairRank g X P ≤ (H ∩ (P \ Z)).card := by
  obtain ⟨f,hf,he⟩ := repair_rank_labels hg X P
  by_cases hm : (univ.image f).card ≤ 1
  · rw [show repairRank g X P = 0 by omega,mul_zero]; exact Nat.zero_le _
  have ht := charges hc f (fun e h => hf e (.inl h)) (lt_of_not_ge hm)
  have hs : H ∩ changes g f ⊆ (H ∩ (P \ Z)) ∪ (H ∩ Z) := by
    intro e h
    obtain ⟨hh,hi⟩ := mem_inter.mp h
    by_cases hu : e ∈ Z
    · exact mem_union_right _ (mem_inter.mpr ⟨hh,hu⟩)
    have hp : e ∈ P := of_not_not fun hx => (mem_filter.mp hi).2 (hf e (.inr hx))
    exact mem_union_left _ (mem_inter.mpr ⟨hh,mem_sdiff.mpr ⟨hp,hu⟩⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  rw [← he,Nat.mul_sub_left_distrib,mul_one]
  omega

omit [Fintype I] in
theorem Outside.price [Nonempty V] (ho : Outside g l D) (h : Blocks g k l)
    (hg : Connected g univ) {r : Fin 3} (hr : r ≠ j)
    (hz : (edges k r.succ ∩ Z).card + D.card ≤ 2) (P : Finset E) :
    2 * repairRank g (color (cut k j) true) P ≤ (edges k r.succ ∩ (P \ Z)).card :=
  price_of_width (t := 2) hg (fun _ => ho.width h hg hr) hz P

#print axioms price_of_width
#print axioms Outside.price

end
end RailBridge.CubicLinks
