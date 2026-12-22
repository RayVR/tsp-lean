import CycleMidpoint.OddPair

/-!
# Common labels on the selected cycles
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}


variable {r : V} {a b x y z : ↥P} {U : Finset V} {L : Finset E}

omit [Fintype V] in
theorem Pattern.misses (p : Pattern g C v 0 L)
    (hl : ∀ e, (g e).1 ≠ (g e).2) : v ∉ vertices g L := by
  intro hv
  have h := card_pos.mpr ((vertex_iff hl).mp hv)
  rw [p.deg v (vertices_mono p.sub hv), if_pos rfl] at h
  exact lt_irrefl 0 h

theorem Selected.contact_edge (p : Selected g r a b v)
    (pat : Pattern g a.val v 0 L) (f : V → Bool)
    (hl : ∀ e ∈ L, f (g e).1 = f (g e).2)
    (hax : meet g P a x) (hbx : meet g P b x)
    (hex : ∀ d, meet g P a d → d = b ∨ d = x ∨ d = y)
    {i j : Bool} (hi : ∀ t ∈ vertices g x.val, i = f t)
    (hj : ∀ t ∈ vertices g y.val, j = f t) (hne : i ≠ j) :
    ∃ e ∈ a.val, (g e).1 ∈ vertices g x.val ∧ (g e).2 ∈ vertices g x.val ∧
      i = f (g e).1 := by
  obtain ⟨w, hw⟩ := hax.2
  obtain ⟨hwa, hwx⟩ := mem_inter.mp hw
  have hwv : w ≠ v := fun he => p.no_third hax.1.symm hbx.1.symm (he ▸ hwx)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (L ∩ star g w).card by
    rw [pat.deg w hwa, if_neg hwv]; exact Nat.one_pos)
  obtain ⟨hem,hew⟩ := mem_inter.mp he
  have ha : i = f (g e).1 := by
    rcases (star_iff p.loopless).mp hew with h|h
    · rw [h]; exact hi w hwx
    · rw [hl e hem, h]; exact hi w hwx
  have both (u) (hu : u ∈ vertices g L) (hiu : i = f u) : u ∈ vertices g x.val := by
    have hn : u ≠ v := fun h => pat.misses p.loopless (h ▸ hu)
    obtain ⟨d, had, hdb, hud⟩ := p.partner (vertices_mono pat.sub hu) hn
    rcases hex d had with he|he|he
    · exact (hdb he).elim
    · exact he ▸ hud
    · exact (hne (hiu.trans (hj u (he ▸ hud)).symm)).elim
  exact ⟨e, pat.sub hem, both _ (ends_mem hem).1 ha,
    both _ (ends_mem hem).2 (ha.trans (hl e hem)), ha⟩


theorem Selected.labels_agree (p : Selected g r a b v) (hza : z ≠ a) (hzb : z ≠ b)
    (f : V → Bool) (hc : ∀ e ∉ a.val ∪ b.val, e ∉ z.val → f (g e).1 = f (g e).2)
    (ht : (meet g P a z ∨ meet g P b z) ∨
      ∃ L, Pattern g a.val v 0 L ∧ ∀ e ∈ L, f (g e).1 = f (g e).2)
    {i j : V} (hai : i ∈ vertices g a.val ∪ vertices g b.val) (hiv : i ≠ v)
    (hiz : i ∉ vertices g z.val) (haj : j ∈ vertices g a.val ∪ vertices g b.val)
    (hjv : j ≠ v) (hjz : j ∉ vertices g z.val) : f i = f j := by
  obtain ⟨F,hF⟩ := p.best.labels f
  have hcol (d : ↥P) (hd : d ∉ ({a,b,z} : Finset ↥P)) :
      ∀ t ∈ vertices g d.val, F d = f t := by
    simp only [mem_insert, mem_singleton, not_or] at hd
    exact hF d fun e he => hc e (p.off_edge hd.1 hd.2.1 he)
      (disjoint_left.mp (p.best.separate d.prop z.prop (val_ne hd.2.2)) he)
  have hlinks : ∀ u ∉ ({a,b,z} : Finset ↥P), ∀ w ∉ ({a,b,z} : Finset ↥P),
      meet g P u w → F u = F w := by
    intro u hu w hw huw
    obtain ⟨t,ht⟩ := huw.2
    exact (hcol u hu t (mem_inter.mp ht).1).trans (hcol w hw t (mem_inter.mp ht).2).symm
  have next (t) (ht : t ∈ vertices g a.val ∪ vertices g b.val)
      (htv : t ≠ v) (htz : t ∉ vertices g z.val) :
      ∃ u ∉ ({a,b,z} : Finset ↥P), (meet g P a u ∨ meet g P b u) ∧ t ∈ vertices g u.val := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨u,hau,hub,hu⟩ := p.partner h htv
      have huz : u ≠ z := fun h => htz (h ▸ hu)
      exact ⟨u, by simp [hau.1.symm,hub,huz], .inl hau, hu⟩
    · obtain ⟨u,hbu,hua,hu⟩ := p.reverse.partner h htv
      have huz : u ≠ z := fun h => htz (h ▸ hu)
      exact ⟨u, by simp [hua,hbu.1.symm,huz], .inr hbu, hu⟩
  obtain ⟨s, hs, hns, his⟩ := next i hai hiv hiz
  obtain ⟨t, ht', hnt, hjt⟩ := next j haj hjv hjz
  rw [← hcol s hs i his, ← hcol t ht' j hjt]
  by_contra hdif
  obtain ⟨has,hbs,hat,hbt,hex⟩ := p.pair z F hlinks s hs t ht' hns hnt hdif
  rcases ht with hn|⟨L,pat,hL⟩
  · rcases hex z hn with he|he|he|he
    · exact hza he
    · exact hzb he
    · exact hs (by simp [he])
    · exact ht' (by simp [he])
  have htwin (d) (hd : meet g P a d) : d = b ∨ d = s ∨ d = t :=
    (hex d (.inl hd)).resolve_left hd.1.symm
  obtain ⟨e, he, heu, hew, heF⟩ :=
    p.contact_edge pat f hL has hbs htwin (hcol s hs) (hcol t ht') hdif
  obtain ⟨e', he', heu', hew', heF'⟩ :=
    p.contact_edge pat f hL hat hbt (fun d hd => (htwin d hd).imp_right Or.symm)
      (hcol t ht') (hcol s hs) (Ne.symm hdif)
  have hne : e ≠ e' := fun h => hdif (heF.trans (h.symm ▸ heF'.symm))
  exact p.best.no_two_edges p.quartic p.loopless a.prop s.prop t.prop b.prop
    (val_ne has.1) (val_ne hat.1) (val_ne p.ne) (val_ne (ne_of_apply_ne F hdif))
    (val_ne hbs.1.symm) (val_ne hbt.1.symm) ⟨v, mem_inter.mpr ⟨p.left,p.right⟩⟩
    (meet_symm _ _ hbs).2 (meet_symm _ _ hbt).2 he he' hne heu hew heu' hew'


theorem Selected.orient (p : Selected g r a b v) (hza : z ≠ a) (hzb : z ≠ b)
    (hcover : border g U \ (a.val ∪ b.val) ⊆ z.val)
    (pat : Pattern g a.val v 0 L) (hd : Disjoint L (border g U))
    (hu : 2 ≤ U.card) (hv : 2 ≤ Uᶜ.card) :
    ∃ S : Finset V, border g S = border g U ∧ 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧
      ∀ w ∈ S, w ∈ vertices g a.val ∪ vertices g b.val → w ≠ v → w ∈ vertices g z.val := by
  let f := fun w => decide (w ∈ U)
  have hflat : ∀ e ∉ a.val ∪ b.val, e ∉ z.val → f (g e).1 = f (g e).2 :=
    fun _ he hz => edge_flat fun hc => hz (hcover (mem_sdiff.mpr ⟨hc, he⟩))
  have hl : ∀ e ∈ L, f (g e).1 = f (g e).2 :=
    fun _ he => edge_flat (disjoint_left.mp hd he)
  by_cases h : ∀ w ∈ U, w ∈ vertices g a.val ∪ vertices g b.val → w ≠ v → w ∈ vertices g z.val
  · exact ⟨U,rfl,hu,hv,h⟩
  push_neg at h
  obtain ⟨i,hi,hmi,hiv,hiz⟩ := h
  refine ⟨Uᶜ, by ext; simp only [mem_border,mem_compl,not_iff_not], hv, by simpa using hu, ?_⟩
  intro w hw hmw hwv
  refine not_not.mp (fun hwz => ?_)
  have hval := p.labels_agree hza hzb f hflat (.inr ⟨L,pat,hl⟩)
    hmi hiv hiz hmw hwv hwz
  exact (mem_compl.mp hw) (by simpa [f,hi] using hval)

end CycleMidpoint
