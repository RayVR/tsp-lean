import LinkPaths.Groups
import LinkPaths.Meetings
import LinkPaths.Network
import SixBlocks.LinkCycles
import SixBlocks.Terminals

/-!
# Twelve tours without prescribed classes

A group of two links costs one unit. A group of three costs two.
Each meeting uses two links in the same group. Adjacent meetings
must use different pairs. Six units suffice at minimum cut six.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

/-- A common set of labels for the groups, with a connected even
partition for each order. No link belongs to two groups. -/
def GroupOrders {V E J : Type} [Fintype E] [DecidableEq E]
    (g : E → V × V) (G : J → Finset E) : Prop :=
  (∀ i j, ∀ e ∈ G i, e ∈ G j → i = j) ∧
  ∃ (D : Finset E) (c : E → Fin 3), Orders g D c ∧
    (∀ j, Set.InjOn c (G j)) ∧ ∀ j, G j ⊆ D

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {a : B × Hub ≃ E × Bool}
    {U F : B → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (F i)]
    {d : ∀ i, F i → U i × U i} {t : ∀ i, Hub → U i}
    {k n : B → ℕ} {T : ∀ i, Fin (n i) → Fin 3 → F i}
variable {W A : Type} [Fintype W] [Fintype A] [DecidableEq W] [DecidableEq A]
    {h : A → (Sigma U ⊕ W) × (Sigma U ⊕ W)} {l : A → Sigma F ⊕ E}
    {J : Type} [Fintype J] {G : J → Finset E} {X : W → Finset E}
open FractionalCuts TSPRealTours

theorem group_classes
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hs : ∀ j, 2 ≤ (G j).card ∧ (G j).card ≤ 3)
    (hw : (∑ j, (G j).card) ≤ Fintype.card J + 6)
    (hd : ∀ i j, ∀ e ∈ G i, e ∈ G j → i = j) :
    ∃ c : E → Fin 3, (∀ i, Connected (baseSix a) (univ.filter fun e => c e = i)) ∧
      ∀ j, Set.InjOn c (G j) := by
  have hh : (∑ j, (G j).card) ≤ 3 * Fintype.card J :=
    (sum_le_sum fun j (_ : j ∈ univ) => (hs j).2).trans (by simp [Nat.mul_comm])
  refine Precolor.groups (by simpa using six_border h6) hd (by simpa using hs) ?_ ?_
  · rw [Fintype.card_fin]
    omega
  rw [Fintype.card_fin]
  omega

#print axioms group_classes

theorem group_orders
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hs : ∀ j, 2 ≤ (G j).card ∧ (G j).card ≤ 3)
    (hw : (∑ j, (G j).card) ≤ Fintype.card J + 6)
    (hd : ∀ i j, ∀ e ∈ G i, e ∈ G j → i = j) :
    GroupOrders (baseSix a) G := by
  obtain ⟨c,hc,hi⟩ := group_classes h6 hs hw hd
  exact ⟨hd,univ,c,orders_of_classes hc,hi,fun _ => subset_univ _⟩

omit [Fintype J] in
/-- Only the links in the groups need prescribed bits.
Connectivity is required of the two rows in each order. -/
theorem order_group_tours [Nontrivial B]
    (ha : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (ho : GroupOrders (baseSix a) G)
    (hg : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (ht : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, 6 + (P i).card ≤ k i)
    (H : Routes (varied a d t) h l)
    (hl : ∀ a, (h a).1 ≠ (h a).2)
    (hb : ∀ w, ∃ j, X w ⊆ G j)
    (hX : ∀ w, (X w).card = 2)
    (hL : ∀ w a, a ∈ star h (.inr w) → ∃ e ∈ X w, l a = .inr e)
    (he : ∀ w e, e ∈ X w →
      ((star h (.inr w)).filter fun a => l a = .inr e).card = 2)
    (hn : ∀ v w a, a ∈ star h (.inr v) → a ∈ star h (.inr w) → X v = X w → v = w) :
    SubtourFeasible (graphPoint 4 h) ∧
    ∀ r, ∃ L : Fin 6 × Bool → List (Sigma U ⊕ W), (∀ i, IsTour r (L i)) ∧
      ∀ f : (Sigma U ⊕ W) → (Sigma U ⊕ W) → ℝ,
      (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
      (∀ i j, 0 ≤ f i j) → (∀ i j k, f i k ≤ f i j + f j k) →
      (∑ i, pathCost f r (L i) r) / 12 ≤ 4/3 * objective f (graphPoint 4 h) -
        (∑ e ∈ saved h l P, f (h e).1 (h e).2) / 6 := by
  obtain ⟨hd,D,c,hc,hi,hD⟩ := ho
  obtain ⟨z,m,M,hz⟩ := meeting_classes hi hd hb hX hL he hn
  refine order_tours ha hc hg hr ht P hk H M hl ?_
  intro w u hu
  obtain ⟨e,he',h⟩ := hz _ _ hu
  obtain ⟨j,hj⟩ := hb w
  exact ⟨e,hD _ (hj he'),h⟩

#print axioms order_group_tours

/-- At most three disjoint triples, six disjoint pairs or a mixture
of the two. The number of meetings in a triple has no fixed limit. -/
theorem group_tours [Nontrivial B]
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (hs : ∀ j, 2 ≤ (G j).card ∧ (G j).card ≤ 3)
    (hw : (∑ j, (G j).card) ≤ Fintype.card J + 6)
    (hg : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (ht : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, 6 + (P i).card ≤ k i)
    (H : Routes (varied a d t) h l)
    (hl : ∀ a, (h a).1 ≠ (h a).2)
    (hd : ∀ i j, ∀ e ∈ G i, e ∈ G j → i = j)
    (hb : ∀ w, ∃ j, X w ⊆ G j)
    (hX : ∀ w, (X w).card = 2)
    (hL : ∀ w a, a ∈ star h (.inr w) → ∃ e ∈ X w, l a = .inr e)
    (he : ∀ w e, e ∈ X w →
      ((star h (.inr w)).filter fun a => l a = .inr e).card = 2)
    (hn : ∀ v w a, a ∈ star h (.inr v) → a ∈ star h (.inr w) → X v = X w → v = w) :
    SubtourFeasible (graphPoint 4 h) ∧
    ∀ r, ∃ L : Fin 6 × Bool → List (Sigma U ⊕ W), (∀ i, IsTour r (L i)) ∧
      ∀ f : (Sigma U ⊕ W) → (Sigma U ⊕ W) → ℝ,
      (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
      (∀ i j, 0 ≤ f i j) → (∀ i j k, f i k ≤ f i j + f j k) →
      (∑ i, pathCost f r (L i) r) / 12 ≤ 4/3 * objective f (graphPoint 4 h) -
        (∑ e ∈ saved h l P, f (h e).1 (h e).2) / 6 := by
  exact order_group_tours (distinct_ports h6) (group_orders h6 hs hw hd)
    hg hr ht P hk H hl hb hX hL he hn

#print axioms group_tours

end
end RailBridge.SixBlock
