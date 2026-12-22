import CycleMidpoint.DenseSet
import CycleMidpoint.SwitchedScore

/-!
# Two stable odd cycles give a rooted change
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}


variable {r : V} {a b z : ↥P} {U : Finset V} {L M : Finset E}

theorem Obstruction.visible_only (p : Obstruction g r a b z v U) :
    U ⊆ vertices g a.val ∪ vertices g b.val := by
  by_contra h
  have nh := sdiff_nonempty.mpr h
  obtain ⟨hi,hj,_⟩ := p.counts
  obtain ⟨T,Y,x,y,ht,hxy,hx,hy,hs,he,h₁,h₂⟩ :=
    hidden_arc p.best.toMaximum p.quartic p.loopless p.six a.prop b.prop z.prop
      (val_ne p.ne) (val_ne p.za.symm) (val_ne p.zb.symm) p.left p.right U _ rfl p.off p.two
      (fun w hw hm => p.contacts w hw (mem_union.mpr hm)) hi hj nh
  have two (d : ↥P) (hd : (vertices g d.val ∩ U ∩ vertices g z.val).card = 2) :
      2 ≤ (vertices g z.val ∩ vertices g d.val).card := by
    rw [inter_comm (vertices g z.val),← hd]
    exact card_le_card (inter_subset_inter_right inter_subset_left)
  rcases ht with rfl|rfl
  · have p' : Exchange g r a b z v x y U :=
      ⟨p.toSelected,p.za,p.zb,hxy,hx,hy,p.off,p.contacts,.inl (two b p.b_size)⟩
    exact p'.impossible hs he h₁ h₂
  · have hoff := p.off
    rw [union_comm] at hoff
    have p' : Exchange g r b a z v x y U := by
      refine ⟨p.reverse,p.zb,p.za,hxy,hx,hy,hoff,?_,?_⟩
      · rw [union_comm]; exact p.contacts
      rcases hi with hi|hi
      · exact Or.inr (fun e h => (mem_inter.mp ((p.lone hi).2 ▸ h :
          e ∈ b.val ∩ star g v)).2)
      exact .inl (two a hi)
    rw [union_comm (vertices g a.val)] at h₁ h₂
    exact p'.impossible hs he h₁ h₂


theorem Selected.cut_bound (p : Selected g r a b v)
    (hs : ∀ v w : V, v ≠ w → (star g v ∩ star g w).card ≤ 1)
    (hn : ¬HasChange g r) (hl : Pattern g a.val v 0 L) (hm : Pattern g b.val v 2 M)
    (hd : Disjoint A (L ∪ M)) (he : A ∪ (L ∪ M) = a.val ∪ b.val)
    (hu : 2 ≤ U.card) (hc : 2 ≤ Uᶜ.card) :
    4 + (A ∩ border g U).card ≤ (border g U).card + ((L ∪ M) ∩ border g U).card := by
  by_contra hbad
  have h6 := p.six U hu hc
  have hev := union_even (p.best.even a.prop) (p.best.even b.prop)
    (p.best.separate a.prop b.prop (val_ne p.ne))
  have hle := (bad_cut_bounds p.quartic hev hd he h6 hbad).2
  obtain ⟨z,hza,hzb,hoff,h2,hD⟩ := p.split h6 hle
  obtain ⟨hL,hM⟩ := disjoint_union_left.mp hD
  obtain ⟨S,hS,hcS,hcS',hct⟩ := p.orient hza hzb hoff hl hL hu hc
  have h' : Obstruction g r a b z v S :=
    ⟨p,hza,hzb,hcS,hcS',by rwa [hS],by rwa [hS],hct,
      ⟨L,hl,by rwa [hS]⟩,⟨M,hm,by rwa [hS]⟩⟩
  exact hn (h'.visible hs h'.visible_only)


/-- Opposite changes at the common vertex preserve all degree and cut bounds. -/
theorem Selected.change (p : Selected g r a b v)
    (hs : ∀ v w : V, v ≠ w → (star g v ∩ star g w).card ≤ 1) :
    HasChange g r := by
  by_contra hn
  obtain ⟨D,H,hd,_,hu,ld,hh⟩ := (p.best.circuit a.prop).pattern p.loopless p.left p.ao
  obtain ⟨L,K,he,hL,hv,ll,hk⟩ := (p.best.circuit b.prop).pattern p.loopless p.right p.bo
  have sep := p.best.separate a.prop b.prop (val_ne p.ne)
  have hdj : Disjoint (L ∪ H) (D ∪ K) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨sep.symm.mono ll.sub ld.sub, he⟩,
       disjoint_union_right.mpr ⟨hd.symm, sep.mono hh.sub hk.sub⟩⟩
  have hu' : L ∪ H ∪ (D ∪ K) = a.val ∪ b.val := by
    rw [← hu,← hv]; ac_rfl
  apply hn
  refine ⟨L ∪ H, D ∪ K, hdj, hL.mono subset_union_left, ?_, ?_, ?_⟩
  · rw [hu']
    exact disjoint_left.mpr fun _ h h' => (mem_union.mp h).elim
      (fun he => p.ar ((vertex_iff p.loopless).mpr ⟨_,mem_inter.mpr ⟨he,h'⟩⟩))
      (fun he => p.br ((vertex_iff p.loopless).mpr ⟨_,mem_inter.mpr ⟨he,h'⟩⟩))
  · intro t
    rw [degree_union (sep.symm.mono ll.sub hh.sub), degree_union (sep.mono ld.sub hk.sub)]
    by_cases ht : t = v
    · subst t
      rw [ll.deg _ p.right, hh.deg _ p.left, ld.deg _ p.left, hk.deg _ p.right]
    have h₁ : (H ∩ star g t).card = (D ∩ star g t).card := by
      by_cases ha : t ∈ vertices g a.val
      · rw [hh.deg _ ha,ld.deg _ ha,if_neg ht,if_neg ht]
      · rw [hh.zero p.loopless ha,ld.zero p.loopless ha]
    have h₂ : (K ∩ star g t).card = (L ∩ star g t).card := by
      by_cases hb : t ∈ vertices g b.val
      · rw [hk.deg _ hb,ll.deg _ hb,if_neg ht,if_neg ht]
      · rw [hk.zero p.loopless hb,ll.zero p.loopless hb]
    omega
  · intro U hU hUc
    exact ⟨p.cut_bound hs hn ld hk hdj hu' hU hUc,
      p.reverse.cut_bound hs hn ll hh hdj.symm
        (by rw [union_comm (D ∪ K),hu',union_comm]) hU hUc⟩

#print axioms Selected.change

end CycleMidpoint
