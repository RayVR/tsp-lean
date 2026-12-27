import LinkPaths.Orders
import LinkPaths.Connections

/-!
# Paths from three connected even partitions

Each marked link keeps its bit in the two copies of a cyclic order.
Each block can change its internal colors at each copy.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank
open scoped Classical

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {a : B × Hub ≃ E × Bool} {D : Finset E} {c : E → Fin 3}
    {U F : B → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (F i)]
    {d : ∀ i, F i → U i × U i} {t : ∀ i, Hub → U i}
    {k n : B → ℕ} {T : ∀ i, Fin (n i) → Fin 3 → F i}

omit [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] in
theorem class_rows [Nontrivial B]
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hc : Orders (baseSix a) D c)
    (ht : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, 6 + (P i).card ≤ k i) :
    ∃ p Z, Repaired (k := 6) (varied a d t) p Z ∧
      (∀ j e, e ∈ D → c e ≠ (slot j).1 → p j (.inr e) = decide (c e = (slot j).1 + 1)) ∧
      (∀ i j e, (slot i).1 = (slot j).1 → p i (.inr e) = p j (.inr e)) ∧
      (∀ e, copies Z (.inr e) = 0) ∧
      (∀ i u, u ∈ P i → copies Z (.inl ⟨i,u⟩) = 0) ∧
      ∀ j i v, PathSubtour.Nonconstant (fun s => p j (.inl ⟨i,T i v s⟩)) := by
  obtain ⟨x,hx,hf⟩ := hc
  let q j := x (slot j).1
  have H : Repaired (baseSix a) q (fun _ => ∅) :=
    ⟨fun _ b => (hx _ b).2,fun j => by simpa only [q,union_empty] using
      (hx (slot j.1).1 j.2).1,fun _ => by simp [copies]⟩
  obtain ⟨p,Z,hr,hl,hm,hz,hp⟩ :=
    H.expand (fun i j => two_ports hd (hx (slot j).1) i) ht P hk
  refine ⟨p,Z,hr,fun j e he h => (hl _ _).trans (hf _ _ he h),?_,
    fun e => (hz e).trans (by simp [copies]),hp,hm⟩
  intro i j e h
  simp only [hl,q,h]

#print axioms class_rows

variable {W A : Type} [Fintype W] [Fintype A] [DecidableEq W] [DecidableEq A]
    {h : A → (Sigma U ⊕ W) × (Sigma U ⊕ W)} {l : A → Sigma F ⊕ E}
    {z : A → Fin 3} {m : W → Fin 3}

/-- All unchanged links and the prescribed spare edges in the blocks. -/
def saved (h : A → (Sigma U ⊕ W) × (Sigma U ⊕ W)) (l : A → Sigma F ⊕ E)
    (P : ∀ i, Finset (F i)) : Finset A :=
  univ.filter fun u => (∀ w, u ∉ star h (.inr w)) ∧
    match l u with
    | .inr _ => True
    | .inl ⟨i,e⟩ => e ∈ P i

theorem routed_rows [Nontrivial B]
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hc : Orders (baseSix a) D c)
    (hg : ∀ i e, (d i e).1 ≠ (d i e).2)
    (ht : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, 6 + (P i).card ≤ k i)
    (H : Routes (varied a d t) h l) (M : Turns h z m)
    (hl : ∀ a, (h a).1 ≠ (h a).2)
    (hs : ∀ w u, u ∈ star h (.inr w) → ∃ e ∈ D, l u = .inr e ∧ z u = c e) :
    ∃ p : Fin 6 → Sigma F ⊕ E → Bool, ∃ Z, Repaired (k := 6) h (fun j => p j ∘ l) Z ∧
      (∀ e ∈ saved h l P, copies Z e = 0) ∧
      ∀ j i v, PathSubtour.Nonconstant (fun s => p j (.inl ⟨i,T i v s⟩)) := by
  obtain ⟨p,Z,R,hf,hr,hz,hp,hm⟩ := class_rows hd hc ht P hk
  refine ⟨p,M.restored l p Z,R.route H M (varied_loopless hd hg t) hl ?_ ?_ ?_,?_,hm⟩
  · intro w u hu j hj
    obtain ⟨e,hd',he,hc'⟩ := hs _ _ hu
    rw [he,hc']
    exact hf _ e hd' (hc' ▸ hj)
  · intro w u hu i j hij
    obtain ⟨e,_,he,_⟩ := hs _ _ hu
    rw [he]
    exact hr i j e hij
  · intro w u hu
    obtain ⟨e,_,he,_⟩ := hs _ _ hu
    rw [he]
    exact hz e
  intro u hu
  obtain ⟨hn,hs'⟩ := (mem_filter.mp hu).2
  rw [M.unchanged l p Z hn]
  cases he : l u with
  | inl r =>
    rw [he] at hs'
    exact hp _ _ hs'
  | inr e => exact hz e

#print axioms routed_rows

open FractionalCuts TSPRealTours

/-- The new cities can be adjacent. Each one lies on two paths from
different classes. The class absent at each city must change at
each edge between new cities. -/
theorem order_tours [Nontrivial B]
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hc : Orders (baseSix a) D c)
    (hg : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (ht : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, 6 + (P i).card ≤ k i)
    (H : Routes (varied a d t) h l) (M : Turns h z m)
    (hl : ∀ a, (h a).1 ≠ (h a).2)
    (hs : ∀ w u, u ∈ star h (.inr w) → ∃ e ∈ D, l u = .inr e ∧ z u = c e) :
    SubtourFeasible (graphPoint 4 h) ∧
    ∀ r, ∃ L : Fin 6 × Bool → List (Sigma U ⊕ W), (∀ i, IsTour r (L i)) ∧
      ∀ f : (Sigma U ⊕ W) → (Sigma U ⊕ W) → ℝ,
      (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
      (∀ i j, 0 ≤ f i j) → (∀ i j k, f i k ≤ f i j + f j k) →
      (∑ i, pathCost f r (L i) r) / 12 ≤ 4/3 * objective f (graphPoint 4 h) -
        (∑ e ∈ saved h l P, f (h e).1 (h e).2) / 6 := by
  obtain ⟨p,Z,R,hz,_⟩ := routed_rows hd hc hg ht P hk H M hl hs
  have hh := H.regular M (varied_loopless hd hg t) hl (varied_regular a hr)
  refine ⟨repaired_feasible R.even R.connected R.once (by simp) hl hh,fun r => ?_⟩
  letI : Nontrivial (Sigma U ⊕ W) := by
    obtain ⟨i,j,hij⟩ := exists_pair_ne B
    exact ⟨⟨.inl ⟨i,t i (false,0)⟩,.inl ⟨j,t j (false,0)⟩,
      fun he => hij (congrArg Sigma.fst (Sum.inl.inj he))⟩⟩
  obtain ⟨L,hL,hw⟩ := R.tours (by decide) _ hz r
  refine ⟨L,hL,fun f fs fz fn ft => ?_⟩
  have h' := hw f fs fz fn ft
  norm_num at h'
  linarith only [h']

#print axioms order_tours

/-- A connected class partition on the links suffices for all orders. -/
theorem routed_tours [Nontrivial B]
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hc : ∀ i, Connected (baseSix a) (univ.filter fun e => c e = i))
    (hg : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (ht : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, 6 + (P i).card ≤ k i)
    (H : Routes (varied a d t) h l) (M : Turns h z m)
    (hl : ∀ a, (h a).1 ≠ (h a).2)
    (hs : ∀ w u, u ∈ star h (.inr w) → ∃ e, l u = .inr e ∧ z u = c e) :
    SubtourFeasible (graphPoint 4 h) ∧
    ∀ r, ∃ L : Fin 6 × Bool → List (Sigma U ⊕ W), (∀ i, IsTour r (L i)) ∧
      ∀ f : (Sigma U ⊕ W) → (Sigma U ⊕ W) → ℝ,
      (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
      (∀ i j, 0 ≤ f i j) → (∀ i j k, f i k ≤ f i j + f j k) →
      (∑ i, pathCost f r (L i) r) / 12 ≤ 4/3 * objective f (graphPoint 4 h) -
        (∑ e ∈ saved h l P, f (h e).1 (h e).2) / 6 := by
  refine order_tours hd (orders_of_classes hc) hg hr ht P hk H M hl ?_
  intro w u hu
  simpa using hs w u hu

#print axioms routed_tours

end
end RailBridge.SixBlock
