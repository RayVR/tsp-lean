import ForkGraph

/-!
# Join two adjacent vertices and bypass two of their edges

The path has edges p, e, q and four different vertices. Identify
the two middle vertices. Replace the path by one edge between its
outer ends. The two unused indices give loops. Each cut can lose
at most two edges, and only if the two outer ends lie opposite
the two middle vertices.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

/-- The only common edge at the middle vertices is e. -/
structure Bypass {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (t v : V) (e p q : E) (i j : Rest v) : Prop where
  tv : t ≠ v
  it : i.val ≠ t
  jt : j.val ≠ t
  ij : i ≠ j
  left : g p = (t,i.val) ∨ g p = (i.val,t)
  right : g q = (v,j.val) ∨ g q = (j.val,v)
  shared : star g t ∩ star g v = {e}

namespace Bypass

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {t v : V} {e p q : E} {i j : Rest v}

variable (h : Bypass g t v e p q i j)

def graph (d : E) : Rest v × Rest v :=
  if d = p then (i,j) else if d = q then (i,i) else merge g h.tv d

/-- The new edge uses the index p. -/
def port (p q d : E) := if d = q then p else d

include h

theorem middle : e ∈ star g t ∧ e ∈ star g v :=
  mem_inter.mp (h.shared.symm ▸ mem_singleton_self e)

theorem first : p ∈ star g t ∧ p ∉ star g v := by
  rcases h.left with he|he <;> simp [star,he,h.it,h.tv,i.property]

theorem last : q ∉ star g t ∧ q ∈ star g v := by
  rcases h.right with he|he <;> simp [star,he,h.jt,h.tv.symm,j.property]

theorem pq : p ≠ q := fun he => h.last.1 (he ▸ h.first.1)
theorem ep : e ≠ p := fun he => h.first.2 (he ▸ h.middle.2)
theorem eq' : e ≠ q := fun he => h.last.1 (he ▸ h.middle.1)

theorem at_middle : star h.graph ⟨t,h.tv⟩ =
    (star g t \ {e,p}) ∪ (star g v \ {e,q}) := by
  ext d
  by_cases hd : d = p
  · subst d
    simp only [mem_union,mem_sdiff,mem_insert,mem_singleton,h.first.2]
    simp [star,graph,h.it,h.jt,Subtype.ext_iff]
  by_cases hd' : d = q
  · subst d
    simp only [mem_union,mem_sdiff,mem_insert,mem_singleton,h.last.1]
    simp [star,graph,h.pq.symm]
  have hm : d ∈ star h.graph ⟨t,h.tv⟩ ↔ d ∈ star (merge g h.tv) ⟨t,h.tv⟩ := by
    simp [star,graph,hd,hd']
  rw [hm,merge_star]
  have he : d ∈ star g t ∧ d ∈ star g v ↔ d = e := by
    rw [← mem_inter,h.shared,mem_singleton]
  simp only [mem_union,mem_sdiff,mem_insert,mem_singleton,hd,hd']
  tauto

theorem other_arms (a : Rest v) (ha : a.val ≠ t) :
    (p ∈ star g a.val ↔ a = i) ∧ (q ∈ star g a.val ↔ a = j) := by
  rcases h.left with hp|hp <;> rcases h.right with hq|hq <;>
    simp [star,hp,hq,ha.symm,Ne.symm a.property,Subtype.ext_iff,eq_comm]

theorem port_inj (a : Rest v) (ha : a.val ≠ t) :
    Set.InjOn (port p q) ↑(star g a.val) := by
  have hn : ¬ (p ∈ star g a.val ∧ q ∈ star g a.val) := by
    rw [(h.other_arms a ha).1,(h.other_arms a ha).2]
    exact fun h' => h.ij (h'.1.symm.trans h'.2)
  intro d hd b hb he
  change d ∈ star g a.val at hd
  change b ∈ star g a.val at hb
  unfold port at he
  split_ifs at he <;> subst_vars <;> first | rfl | exact (hn ⟨hd,hb⟩).elim | exact (hn ⟨hb,hd⟩).elim

theorem port_star (a : Rest v) (ha : a.val ≠ t) :
    (star g a.val).image (port p q) = star h.graph a := by
  have hm (d) (hd : d ≠ p) (hd' : d ≠ q) :
      d ∈ star h.graph a ↔ d ∈ star g a.val := by
    rw [← merge_other g h.tv a ha]
    simp [star,graph,hd,hd']
  ext d
  rw [mem_image]
  by_cases hd : d = p
  · subst d
    have hs : p ∈ star h.graph a ↔ a = i ∨ a = j := by
      by_cases h₁ : a = i
      · subst a
        simp [star,graph,h.ij.symm]
      simp [star,graph,h₁,Ne.symm h₁,eq_comm]
    rw [hs,← (h.other_arms a ha).1,← (h.other_arms a ha).2]
    constructor
    · rintro ⟨d,hd,he⟩
      by_cases hq : d = q
      · exact .inr (hq ▸ hd)
      have h' : d = p := by simpa [port,hq] using he
      exact .inl (h' ▸ hd)
    rintro (hp|hq)
    · exact ⟨p,hp,by simp [port]⟩
    exact ⟨q,hq,by simp [port]⟩
  have he : (∃ b ∈ star g a.val, port p q b = d) ↔ d ∈ star g a.val ∧ d ≠ q := by
    constructor
    · rintro ⟨b,hb,rfl⟩
      have hn : b ≠ q := fun hq => hd (by rw [hq]; simp [port])
      simpa [port,hn] using And.intro hb hn
    exact fun ⟨h,hq⟩ => ⟨d,h,by simp [port,hq]⟩
  rw [he]
  by_cases hq : d = q
  · simp [star,graph,hd,hq,h.pq.symm]
  rw [hm d hd hq,and_iff_left hq]

theorem disjoint : Disjoint (star g t \ {e,p}) (star g v \ {e,q}) := by
  refine disjoint_left.mpr fun d hd hd' => (mem_sdiff.mp hd).2 ?_
  have he : d ∈ star g t ∩ star g v := mem_inter.mpr
    ⟨(mem_sdiff.mp hd).1,(mem_sdiff.mp hd').1⟩
  exact mem_insert.mpr (.inl (mem_singleton.mp (h.shared ▸ he : d ∈ ({e} : Finset E))))

theorem sides (hg : Quartic g) :
    (star g t \ {e,p}).card = 2 ∧ (star g v \ {e,q}).card = 2 := by
  rw [card_sdiff (show ({e,p} : Finset E) ⊆ star g t by
    simp [insert_subset_iff,h.middle.1,h.first.1]),card_sdiff
    (show ({e,q} : Finset E) ⊆ star g v by simp [insert_subset_iff,h.middle.2,h.last.2])]
  rw [hg.degree,hg.degree,card_pair h.ep,card_pair h.eq']
  decide

private theorem cut (f : Rest v → Bool) :
    let F := f ∘ fold h.tv
    boundary g F + jump (F i) (F j) =
      boundary h.graph f + (jump (F t) (F i) + jump (F v) (F j)) := by
  intro F
  have hf (a : Rest v) : F a = f a := by simp [F,fold,a.property]
  let old (d : E) := jump (F (g d).1) (F (g d).2)
  let next (d : E) := jump (f (h.graph d).1) (f (h.graph d).2)
  have hs : ∀ d, old d + (if d = p then jump (F i) (F j) else 0) =
      next d + ((if d = p then jump (F t) (F i) else 0) +
        (if d = q then jump (F v) (F j) else 0)) := by
    intro d
    by_cases hd : d = p
    · subst d
      rcases h.left with hpl|hpl <;>
        simp [old,next,hpl,graph,h.pq,hf,jump,eq_comm,add_comm]
    by_cases hq : d = q
    · subst d
      rcases h.right with hqr|hqr <;>
        simp [old,next,hqr,graph,h.pq.symm,hf,jump,eq_comm,h.pq]
    simp [old,next,graph,hd,hq,merge,F]
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using
    sum_congr (rfl : (univ : Finset E) = univ) (fun d _ => hs d)

variable [Fintype V]

theorem quartic (hg : Quartic g) (h6 : SixCuts g) : Quartic h.graph := by
  constructor
  · intro a
    by_cases ha : a.val = t
    · rw [show a = ⟨t,h.tv⟩ from Subtype.ext ha,h.at_middle,card_union_of_disjoint h.disjoint,
        (h.sides hg).1,(h.sides hg).2]
    rw [← h.port_star a ha,card_image_of_injOn (h.port_inj a ha),hg.degree]
  rintro f ⟨x,y,hxy⟩
  let F := f ∘ fold h.tv
  have he (a : Rest v) : F a = f a := by simp [F,fold,a.property]
  have htv : F t = F v := by simp [F,fold,h.tv]
  have hF : PathSubtour.Nonconstant F := ⟨x,y,by rwa [he,he]⟩
  have hb := h.cut f
  change boundary g F + jump (F i) (F j) =
    boundary h.graph f + (jump (F t) (F i) + jump (F v) (F j)) at hb
  rw [← htv] at hb
  by_cases hh : F i = F j ∧ F t ≠ F i
  · have hbig := six_pairs h6 F t v i j h.tv (fun h' => h.ij (Subtype.ext h')) htv hh.1 hh.2
    rw [← hh.1] at hb
    simp only [jump,hh.2,if_false,if_true] at hb
    omega
  have hs : jump (F t) (F i) + jump (F t) (F j) = jump (F i) (F j) := by
    exact (show ∀ a b c : Bool, ¬ (b = c ∧ a ≠ b) →
      jump a b + jump a c = jump b c by decide) _ _ _ hh
  rw [hs] at hb
  exact (Nat.add_right_cancel hb : boundary g F = boundary h.graph f) ▸ hg.cuts _ hF

#print axioms quartic

end Bypass
end
end RailBridge.Paired
