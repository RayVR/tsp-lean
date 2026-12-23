import Prescribed.Prefix
import Prescribed.Erase
import Prescribed.Contacts

/-!
# A separator vertex with only single edges

The path first visits a near neighbor of w. It then enters the far side through the
other separator vertex. At w, at most one active edge leads back to the near side.
The search must also reach w from the far side before it can use a group at w.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}
variable {D : Finset E} {L : Finset (SearchGroup V E)} {c : SearchGroup V E}
    {v : V} {q : ℕ} {X : Fin (3*q) → Finset E}

variable {U : Finset V}

omit [Fintype V] in
private theorem SearchGroups.avoids_bridge (h : SearchGroups g y U L) (hc : c ∈ L)
    (hs : 2 ≤ c.edges.card) (hb : (inside g (insert y U) ∩ border g A).card ≤ 1) :
    Disjoint c.edges (border g A) := by
  rw [disjoint_left]
  intro e he he'
  have hmem : e ∈ inside g (insert y U) ∩ border g A := mem_inter.mpr ⟨h.sub hc he,he'⟩
  have hall : ∀ b ∈ L, ∃ a ∈ b.edges, a ≠ e := by
    intro b hbl
    by_cases hbc : b = c
    · subst b
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (c.edges.erase e).card by
        rw [card_erase_of_mem he]; omega)
      exact ⟨a,(mem_erase.mp ha).2,(mem_erase.mp ha).1⟩
    have hlink := (h.incident _ hbl).1
    exact ⟨_,hlink,fun eq => disjoint_left.mp (h.blocks hbl hc hbc) hlink (eq.symm ▸ he)⟩
  let f (v : V) := decide (v ∈ A)
  have hf (b) (hb' : b ∈ L) : ∃ a ∈ b.edges, f (g a).1 = f (g a).2 := by
    obtain ⟨a,ha,hne⟩ := hall b hb'
    have hh : a ∉ border g A := fun he => hne (card_le_one.mp hb a
      (mem_inter.mpr ⟨h.sub hb' ha,he⟩) e hmem)
    exact ⟨a,ha,by simpa [f] using hh⟩
  have const (v) (hv : v ∈ insert y U) : f y = f v := by
    rcases mem_insert.mp hv with rfl|hv
    · rfl
    exact h.connect f hf _ hv
  obtain ⟨hi,hj⟩ := mem_inside.mp (h.sub hc he)
  apply mem_border.mp he'
  simpa [f] using (const _ hi).symm.trans (const _ hj)

omit [Fintype V] in
private theorem SearchGroups.at_separator (h : SearchGroups g y U L) (hc : c ∈ L)
    {Q P : Finset V} (hy : y ∈ P) (he : c.center ∉ P)
    (hn : (inside g (insert y U) ∩ border g Q).card ≤ 1)
    (hf : (inside g (insert y U) ∩ border g P).card ≤ 2)
    (hb : c.edges ⊆ border g Q ∪ border g P) : c.edges.card ≤ 1 := by
  by_contra! hlarge
  have hd := h.avoids_bridge hc hlarge hn
  have hf' : c.edges ⊆ inside g (insert y U) ∩ border g P := fun e h' =>
    mem_inter.mpr ⟨h.sub hc h',(mem_union.mp (hb h')).resolve_left (disjoint_left.mp hd h')⟩
  have heq := eq_of_subset_of_card_le hf' (hf.trans hlarge)
  have hcst := h.above c hc (fun v => decide (v ∈ P)) fun e he => by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    have hn : e ∉ border g P := fun h => h₂ (heq.symm ▸ mem_inter.mpr ⟨h₁,h⟩)
    simpa using hn
  simp [hy,he] at hcst


variable {Q P : Finset V} {a w u : V}

theorem GateCut.free (H : GateCut g r Q {a,w} P)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : SearchGroups g y U L) (hc : c ∈ L) (hw : c.center = w)
    (hy : y ∈ P) (hr : r ∉ insert y U) (ha : a ∉ insert y U)
    (hu : u ∈ Q) (htu : Touch g w u) (hu' : u ∉ insert y U) :
    c.edges.card ≤ 1 := by
  have hk : w ∈ insert r ({a,w} : Finset V) := by simp
  have hb := H.core_stars hg h6 hn hl
  have hall (e) (he : e ∈ inside g (insert y U)) (hb' : e ∈ border g Q ∪ border g P) :
      e ∈ star g w := by
    rw [← hb] at hb'
    obtain ⟨v,hv,hev⟩ := mem_biUnion.mp hb'
    have hv' : v ∈ insert y U := by
      rcases (CycleMidpoint.star_iff hl).mp hev with h'|h'
      · exact h' ▸ (mem_inside.mp he).1
      exact h' ▸ (mem_inside.mp he).2
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact (hr hv').elim
    · exact (ha hv').elim
    exact hev
  apply h.at_separator (Q := Q) hc hy
  · rw [hw]
    exact fun hp => disjoint_left.mp H.fq hp (by simp)
  · have hlt : inside g (insert y U) ∩ border g Q ⊂ star g w ∩ border g Q := by
      refine ⟨fun e h => mem_inter.mpr ⟨hall e (mem_inter.mp h).1
        (mem_union_left _ (mem_inter.mp h).2),(mem_inter.mp h).2⟩,?_⟩
      intro hs
      obtain ⟨e,he⟩ := htu.2
      have hwQ : w ∉ Q := fun h => disjoint_left.mp H.nq h (by simp)
      have heq : e ∈ border g Q := by
        rcases star_inter_ends htu.1 he with ⟨he₁,he₂⟩|⟨he₁,he₂⟩ <;>
          simp [he₁,he₂,hwQ,hu]
      have hh := mem_inside.mp (mem_inter.mp (hs (mem_inter.mpr
        ⟨(mem_inter.mp he).1,heq⟩))).1
      rcases (CycleMidpoint.star_iff hl).mp (mem_inter.mp he).2 with h|h
      · exact hu' (h ▸ hh.1)
      exact hu' (h ▸ hh.2)
    have := card_lt_card hlt
    rw [H.star_near_border hg h6 hn hl hk] at this
    omega
  · rw [← H.star_far_border hg h6 hn hl hk]
    exact card_le_card fun e h => mem_inter.mpr ⟨hall e (mem_inter.mp h).1
      (mem_union_right _ (mem_inter.mp h).2),(mem_inter.mp h).2⟩
  · rw [← hb]
    exact (h.incident _ hc).2.trans (subset_biUnion_of_mem (star g) (hw.symm ▸ hk))

#print axioms GateCut.free


theorem search_route (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y)
    (l : List V) (hnd : l.Nodup) (hc : l.Chain' (Touch g)) (hh : l.head? = some y)
    (hm : ∀ z ∈ l, z ≠ r ∧ z ≠ x) (hne : l ≠ [y])
    (hroute : ∀ Q K P, GateCut g r Q K P → y ∈ Q → x ∈ P →
      ∃ a w, ({a,w} : Finset V) = K ∧ ∃ (d : List V) (t : V) (e : List V),
        l = d ++ a :: t :: e ∧ (∀ z ∈ d, z ∈ Q) ∧ t ∈ P ∧ ∃ u ∈ d, Touch g w u) :
    ∃ L, SearchGroups g y (((univ.erase r).erase x).erase y) L ∧
      (∀ c ∈ L, c.center = y → c.edges = star g y \ (star g r ∪ star g x)) ∧
      ∀ Q K P, GateCut g r Q K P → y ∈ Q → x ∈ P →
      ∃ v ∈ K, ∀ c ∈ L, c.center = v → c.edges.card ≤ 1 := by
  cases l with
  | nil => simp at hh
  | cons z l =>
    obtain rfl : z = y := by simpa using hh
    let U := ((univ.erase r).erase x).erase z
    have hz : z ∈ (univ.erase r).erase x := by simp [hy.1.symm,hxy.symm]
    have hU : insert z U = (univ.erase r).erase x := insert_erase hz
    have hh' : Joins g univ (insert z U) := by
      rw [hU]
      exact hg.joins_pair hx.1.symm hx.symm.2
    have hs (v) (hv : v ∈ l) : v ∈ U := by
      obtain ⟨hr,hx⟩ := hm v (List.mem_cons_of_mem _ hv)
      exact mem_erase.mpr ⟨fun e => (List.nodup_cons.mp hnd).1 (e ▸ hv),
        mem_erase.mpr ⟨hx,mem_erase.mpr ⟨hr,mem_univ _⟩⟩⟩
    obtain ⟨L,hL,h₁,hr⟩ := search_along hl (show z ∉ U from not_mem_erase _ _)
      hh' hnd hc hs
    refine ⟨L,hL,?_,?_⟩
    · intro c hce he
      rw [h₁ (by simpa using hne) (joins_erase_three hg h6 hl hn hx hy.1.symm hxy.symm)
        c hce he,hU]
      ext e
      simp only [U,mem_sdiff,CycleMidpoint.star_iff hl,mem_inside,mem_erase,mem_union,mem_univ]
      tauto
    intro Q K P H hq hp
    obtain ⟨a,w,rfl,d,t,e,heq,hd,ht,u,hu,htu⟩ := hroute _ _ _ H hq hp
    have hw : w ∈ ({a,w} : Finset V) := by simp
    have ha : a ∈ ({a,w} : Finset V) := by simp
    let W := insert w (P.erase x)
    have hw' : w ∈ W := mem_insert_self _ _
    have hW : W ⊆ insert z U := by
      rw [hU]
      intro v hv
      rcases mem_insert.mp hv with rfl|h'
      · exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hw (disjoint_left.mp H.fq hp),
          mem_erase.mpr ⟨ne_of_mem_of_not_mem hw H.rk,mem_univ _⟩⟩
      exact mem_erase.mpr ⟨(mem_erase.mp h').1,mem_erase.mpr
        ⟨ne_of_mem_of_not_mem (mem_erase.mp h').2 H.rf,mem_univ _⟩⟩
    have had (v) (hv : v ∈ d ++ [a]) : v ∉ W := by
      have hvp : v ∉ P ∧ v ≠ w := by
        rcases List.mem_append.mp hv with h|h
        · exact ⟨disjoint_left.mp H.nf (hd v h),ne_of_mem_of_not_mem hw
            (disjoint_left.mp H.nq (hd v h)) |>.symm⟩
        obtain rfl : v = a := by simpa using h
        exact ⟨disjoint_right.mp H.fq ha,fun e => by simpa [e] using H.size⟩
      simp [W,hvp.1,hvp.2]
    have htW : t ∈ W := mem_insert_of_mem (mem_erase.mpr
      ⟨(hm t (by rw [heq]; simp)).2,ht⟩)
    obtain ⟨T,J,hJ,hT,hprev,hsub⟩ := hr (d ++ [a]) t e (by simpa using heq)
      W htW hW (H.erase_contact hg h6 hl hn hx hp hw).1 had
    refine ⟨w,hw,?_⟩
    intro c hc he
    have hr' : r ∉ insert t T := fun h => by
      have := hT h
      rw [hU] at this
      simp at this
    exact H.free hg h6 hn hl hJ (hsub c hc (he.symm ▸ hw')) he ht hr'
      (hprev a (by simp)) (hd u hu) htu (hprev u (by simp [hu]))

#print axioms search_route


/-- Without a separator the first step can use any neighbor of y other than r and x. -/
theorem search_no_separator (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hx : Touch g r x) (hy : Touch g r y) (hxy : x ≠ y)
    (ho : ¬ ∃ Q K P, GateCut g r Q K P ∧ y ∈ Q ∧ x ∈ P) :
    ∃ L, SearchGroups g y (((univ.erase r).erase x).erase y) L ∧
      (∀ c ∈ L, c.center = y → c.edges = star g y \ (star g r ∪ star g x)) ∧
      ∀ Q K P, GateCut g r Q K P → y ∈ Q → x ∈ P →
      ∃ v ∈ K, ∀ c ∈ L, c.center = v → c.edges.card ≤ 1 := by
  have he : ∃ e ∈ star g y \ star g r, e ∉ star g x := by
    by_contra! he
    have hsub : star g y \ star g r ⊆ star g y ∩ star g x :=
      fun e hi => mem_inter.mpr ⟨(mem_sdiff.mp hi).1,he e hi⟩
    have h := (card_le_card hsub).trans (SixCuts.simple hg h6 hn y x hxy.symm)
    rw [hy.residual_three hg h6 hn] at h
    omega
  obtain ⟨e,he,hex⟩ := he
  have ht : ∃ t, Touch g y t ∧ t ≠ r ∧ t ≠ x := by
    have her := (mem_sdiff.mp he).2
    have hu : ∃ t, t ≠ y ∧ e ∈ star g t := by
      rcases (CycleMidpoint.star_iff hl).mp (mem_sdiff.mp he).1 with h|h
      · exact ⟨(g e).2,(hl e).symm.trans_eq h,(CycleMidpoint.star_iff hl).mpr (Or.inr rfl)⟩
      exact ⟨(g e).1,(hl e).trans_eq h,(CycleMidpoint.star_iff hl).mpr (Or.inl rfl)⟩
    obtain ⟨t,ht,hi⟩ := hu
    exact ⟨t,⟨ht.symm,e,mem_inter.mpr ⟨(mem_sdiff.mp he).1,hi⟩⟩,
      fun h => her (h ▸ hi),fun h => hex (h ▸ hi)⟩
  obtain ⟨t,ht,htr,htx⟩ := ht
  apply search_route hg hl h6 hn hx hy hxy [y,t] (by simp [ht.1])
    (by simpa using ht) rfl _ (by simp)
  · exact fun Q K P h h₁ h₂ => (ho ⟨Q,K,P,h,h₁,h₂⟩).elim
  simp [hy.1.symm,hxy.symm,htr,htx]

#print axioms search_no_separator

end
end RailBridge.Paired
