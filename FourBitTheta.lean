import CoreFlow
import ThetaValues

/-!
# A four-bit flow with no cycle double cover on a peripheral theta

Three edge sets have odd ends r and s. The arms without the last
edges connect the theta away from s. The edges off the theta connect
all vertices other than r and s. No coloring assumption is necessary.
-/

namespace RailBridge.CycleClasses

open Finset Paired Binary

local notation "𝔽" => ZMod 2
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r s : V} {U : Fin 3 → Finset E}

/-- No assignment of four-bit names to even classes can realize the flow
as the sum of the two names on each edge. -/
theorem four_bit_theta
    (hc : ∀ v, (star g v).card = 3) (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (h3 : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      3 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (hne : r ≠ s) (hrs : Disjoint (star g r) (star g s))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hr : ∀ i, (star g r ∩ U i).card = 1) (hs : ∀ i, (star g s ∩ U i).card = 1)
    (he : ∀ i v, v ≠ r → v ≠ s → Even (star g v ∩ U i).card)
    (hk : ∀ f : V → Bool, (∀ e ∈ univ.biUnion U \ star g s, f (g e).1 = f (g e).2) →
      ∀ v, v ≠ s → (∃ e ∈ univ.biUnion U, e ∈ star g v) → f v = f r)
    (hex : ∀ f : V → Bool, (∀ e ∉ univ.biUnion U, f (g e).1 = f (g e).2) →
      ∀ u v, u ≠ r → u ≠ s → v ≠ r → v ≠ s → f u = f v) :
    ∃ F : E → Fin 4 → 𝔽, (∀ j, Flow g (fun e => F e j)) ∧ (∀ e, F e ≠ 0) ∧
      ¬∃ a b : E → Fin 4 → 𝔽, (∀ e, a e ≠ b e) ∧
        (∀ j, Flow g (fun e => if a e = j ∨ b e = j then 1 else 0)) ∧
        ∀ e, a e + b e = F e := by
  let L := univ.biUnion U
  let K := L \ star g s
  let S := univ.filter fun v => v ≠ s ∧ ∃ e ∈ L, e ∈ star g v
  have hcore (f : V → Bool) (hf : ∀ e ∈ K, f (g e).1 = f (g e).2) (v) (h : v ∈ S) :
      f v = f r := hk f hf v (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
  have h1 (e) : e ∈ star g (g e).1 := by simp [Paired.star,Ne.symm (hloop e)]
  have h2 (e) : e ∈ star g (g e).2 := by simp [Paired.star,hloop e]
  have hv (e) (h : e ∈ K) : (g e).1 ∈ S ∧ (g e).2 ∈ S := by
    obtain ⟨hm,hs'⟩ := mem_sdiff.mp h
    exact ⟨mem_filter.mpr ⟨mem_univ _,fun he => hs' (he ▸ h1 e),e,hm,h1 e⟩,
      mem_filter.mpr ⟨mem_univ _,fun he => hs' (he ▸ h2 e),e,hm,h2 e⟩⟩
  obtain ⟨x,hx,hxe⟩ := theta_bit hc hrs hd hr hs hex 0
  obtain ⟨y,hy,hye⟩ := theta_bit hc hrs hd hr hs hex 1
  obtain ⟨p,q,m,hp,hq,hm,hm0,hfix⟩ := complete_off_core h3 hcore hv (fun e => 1 + x e)
  let F (e : E) : Fin 4 → 𝔽 := ![x e + m e, y e, p e, q e]
  have h0 (i) (e) (h : e ∈ U i) : F e 0 = if i = 0 ∨ e ∈ star g s then 0 else 1 := by
    have he : e ∈ L := mem_biUnion.mpr ⟨i,mem_univ _,h⟩
    have hz : m e = 0 := by
      apply hm0
      by_cases hu : (g e).1 = s
      · exact .inr (mem_filter.mpr ⟨mem_univ _,fun h => hloop e (hu.trans h.symm),e,he,h2 e⟩)
      exact .inl (mem_filter.mpr ⟨mem_univ _,hu,e,he,h1 e⟩)
    change x e + m e = _
    rw [hz,add_zero,hxe i e h]
  refine ⟨F,?_,?_,?_⟩
  · intro j
    fin_cases j
    · exact hx.add hm
    · exact hy
    · exact hp
    exact hq
  · intro e h
    have hz (j) : F e j = 0 := congrFun h j
    by_cases he' : e ∈ K
    · obtain ⟨ha,hs'⟩ := mem_sdiff.mp he'
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      by_cases h' : i = 0
      · have hy' : y e = 0 := hz 1
        rw [hye i e hi,if_neg (by simp [h',hs'])] at hy'
        exact one_ne_zero hy'
      have hx' := hz 0
      rw [h0 i e hi,if_neg (by simp [h',hs'])] at hx'
      exact one_ne_zero hx'
    rcases hfix e he' with h|h|h
    · exact one_ne_zero (h.symm.trans (hz 2))
    · exact one_ne_zero (h.symm.trans (hz 3))
    have hx' : x e + m e = 0 := hz 0
    rw [h,add_left_comm,CharTwo.add_self_eq_zero,add_zero] at hx'
    exact one_ne_zero hx'
  rintro ⟨a,b,hab,h,heq⟩
  apply theta_names_impossible hc hne hrs hd hr hs he hab (sum_of_classes hab h)
    (fun w => w 0) (fun w => w 1)
  · intro i e h
    exact (congrFun (heq e) 0).trans (h0 i e h)
  intro i e h
  exact (congrFun (heq e) 1).trans (hye i e h)

#print axioms four_bit_theta

end RailBridge.CycleClasses
