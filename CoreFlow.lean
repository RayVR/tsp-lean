import CoreConnections
import ConnectedFlowPair

/-!
# Two binary flows and a correction in the exterior

Outside a connected core, each edge can receive a one in one of two
flows or a specified bit of a third flow. The latter flow is zero on
all edges incident to the core. Minimum cut three suffices.
-/

namespace RailBridge.Binary

open Finset
open scoped Classical

local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {H T K : Finset E} {S : Finset V} {r : V}

omit [Fintype V] [DecidableEq V] in
private theorem minimal_extension (ha : Connected g univ) (K H : Finset E) :
    ∃ T, K ⊆ T ∧ Connected g (T ∪ H) ∧
      ∀ e ∈ T, e ∉ K → ¬Connected g (T.erase e ∪ H) := by
  let A : Finset (Finset E) := univ.filter fun U => K ⊆ U ∧ Connected g (U ∪ H)
  have hn : A.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,subset_univ _,
    connected_mono ha subset_union_left⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image A card hn
  obtain ⟨hk,ht⟩ := (mem_filter.mp hT).2
  refine ⟨T,hk,ht,fun e he hen hc => ?_⟩
  exact not_le_of_gt (card_erase_lt_of_mem he) (hmin _ (mem_filter.mpr
    ⟨mem_univ _,fun y hy => mem_erase.mpr ⟨ne_of_mem_of_not_mem hy hen,hk hy⟩,hc⟩))

omit [Fintype V] [DecidableEq V] in
private theorem zero_at_bridge {e : E} {x : E → 𝔽}
    (ht : Connected g (T ∪ H)) (hb : ¬Connected g (T.erase e ∪ H))
    (hx : Flow g x) (hs : ∀ a ∉ T ∪ H, x a = 0) : x e = 0 := by
  refine by_contra fun hn => hb ?_
  intro f hf
  let q (v) : 𝔽 := if f v then 1 else 0
  have hu (a : E) (ha : a ≠ e) (h : a ∈ T ∪ H) : f (g a).1 = f (g a).2 := by
    apply hf a
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_erase.mpr ⟨ha,h⟩)
    exact mem_union_right _ h
  have he : x e * diff g q e = 0 := by
    refine Eq.trans (sum_eq_single (f := fun a => x a * diff g q a) (s := univ) e ?_ ?_).symm (hx q)
    · intro a _ ha
      by_cases h : a ∈ T ∪ H
      · simp [diff,q,hu a ha h]
      simp [hs a h]
    simp
  have hq := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  apply ht f
  intro a h
  by_cases ha : a = e
  · subst a
    cases h1 : f (g e).1 <;> cases h2 : f (g e).2 <;> simp [q,h1,h2] at hq ⊢
  exact hu a ha h

private theorem exterior_flow {Z : Finset E}
    (ht : Connected g (T ∪ H)) (hmin : ∀ e ∈ T, e ∉ K → ¬Connected g (T.erase e ∪ H))
    (hk : ∀ e ∈ K, (g e).1 ∈ S ∧ (g e).2 ∈ S)
    (hh : ∀ e ∈ H, (g e).1 ∉ S ∧ (g e).2 ∉ S)
    (hz : Connected g (T ∪ Z)) (hZ : Z ⊆ H) (y : E → 𝔽) :
    ∃ m, Flow g m ∧ (∀ e ∉ H, m e = 0) ∧ ∀ e ∈ H \ Z, m e = y e := by
  obtain ⟨x,hx,he⟩ := flow_on_complement hz (fun e => if e ∈ H then y e else 0)
  have ho (a) (ha : a ∉ T ∪ H) : x a = 0 := by
    have h : a ∉ T ∪ Z := fun h => ha (union_subset_union_right hZ h)
    rw [he a h,if_neg (fun hu => ha (mem_union_right _ hu))]
  refine ⟨fun e => if e ∈ H then x e else 0,?_,fun e hn => if_neg hn,?_⟩
  · intro f
    let q v := if v ∈ S then (0 : 𝔽) else f v
    refine Eq.trans ?_ (hx q)
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ H
    · simp [h,diff,q,(hh e h).1,(hh e h).2]
    by_cases hc : e ∈ K
    · simp [h,diff,q,(hk e hc).1,(hk e hc).2]
    have h0 : x e = 0 := by
      by_cases he : e ∈ T
      · exact zero_at_bridge ht (hmin e he hc) hx ho
      exact ho e (by simp [he,h])
    simp [h0]
  intro e he'
  obtain ⟨hh',hz'⟩ := mem_sdiff.mp he'
  have hn : e ∉ K := fun h => (hh e hh').1 (hk e h).1
  have ht' : e ∉ T := by
    intro h
    apply hmin e h hn
    apply connected_mono ht
    intro a ha
    by_cases he : a = e
    · exact mem_union_right _ (he.symm ▸ hh')
    rcases mem_union.mp ha with ha|ha
    · exact mem_union_left _ (mem_erase.mpr ⟨he,ha⟩)
    exact mem_union_right _ ha
  change (if e ∈ H then x e else 0) = _
  simp only [if_pos hh',he e (by simp [ht',hz'])]

/-- The third flow can fix an arbitrary initial bit on edges missed by the first two. -/
theorem complete_off_core
    (h3 : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      3 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (hc : ∀ f : V → Bool, (∀ e ∈ K, f (g e).1 = f (g e).2) → ∀ v ∈ S, f v = f r)
    (hk : ∀ e ∈ K, (g e).1 ∈ S ∧ (g e).2 ∈ S)
    (y : E → 𝔽) :
    ∃ p q m, Flow g p ∧ Flow g q ∧ Flow g m ∧
      (∀ e, (g e).1 ∈ S ∨ (g e).2 ∈ S → m e = 0) ∧
      ∀ e ∉ K, p e = 1 ∨ q e = 1 ∨ m e = y e := by
  let H := univ.filter fun e => (g e).1 ∉ S ∧ (g e).2 ∉ S
  have hh (e) (h : e ∈ H) : (g e).1 ∉ S ∧ (g e).2 ∉ S := (mem_filter.mp h).2
  have ho (e) (h : e ∉ H) : (g e).1 ∈ S ∨ (g e).2 ∈ S := by
    exact or_iff_not_imp_left.mpr fun ha =>
      by_contra fun hb => h (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
  obtain ⟨T,hkt,ht,hmin⟩ := minimal_extension (connected_of_three_cut g h3) K H
  obtain ⟨X,Y,Z,hX,hY,hZ,hz,hu⟩ := core_connections h3 hc ho hkt ht
  obtain ⟨m,hm,hm0,hme⟩ := exterior_flow ht hmin hk hh hZ hz y
  obtain ⟨p,hp,hpe⟩ := flow_on_complement hX (fun _ => 1)
  obtain ⟨q,hq,hqe⟩ := flow_on_complement hY (fun _ => 1)
  refine ⟨p,q,m,hp,hq,hm,?_,?_⟩
  · intro e h
    exact hm0 e fun he => h.elim (hh e he).1 (hh e he).2
  intro e he
  by_cases hx : e ∈ X
  · by_cases hy : e ∈ Y
    · exact .inr (.inr (hme e (hu (mem_inter.mpr ⟨hx,hy⟩))))
    exact .inr (.inl (hqe e (by simp [he,hy])))
  exact .inl (hpe e (by simp [he,hx]))

#print axioms complete_off_core

end RailBridge.Binary
