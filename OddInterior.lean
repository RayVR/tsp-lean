import OddJoin

/-!
# Omit an interior edge and keep all root edges active

The omitted edge and its two mates have maximum degree two.
After deletion of the root, no vertex can lose all four edges.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u l r : V} {d e f : E} {M : V → Finset E}

omit [Fintype V] in
theorem one_mate (hg : Quartic g) {t : V}
    (hm : M t ⊆ star g t ∧ (M t).card = 2) (hf : f ∈ star g t) :
    ∃ d ∈ star g t, ∀ B, B = M t ∨ B = star g t \ M t → f ∈ B → B = {f,d} := by
  let S := if f ∈ M t then M t else star g t \ M t
  have hh : S ⊆ star g t ∧ S.card = 2 := by
    unfold S
    split
    · exact hm
    exact ⟨sdiff_subset,by rw [card_sdiff hm.1,hg.degree,hm.2]⟩
  have hs : f ∈ S := by by_cases h : f ∈ M t <;> simp [S,h,hf]
  obtain ⟨d,hd⟩ := card_eq_one.mp
    (show (S.erase f).card = 1 by rw [card_erase_of_mem hs,hh.2])
  have he : S = {f,d} := by rw [← hd,insert_erase hs]
  refine ⟨d,hh.1 (by rw [he]; simp),fun B hB hfB => ?_⟩
  rw [← he]
  rcases hB with rfl|rfl
  · exact (if_pos hfB).symm
  exact (if_neg (mem_sdiff.mp hfB).2).symm

omit [Fintype V] in
private theorem degree_mates (hl : ∀ a, (g a).1 ≠ (g a).2)
    (hs : ∀ v w, v ≠ w → (star g v ∩ star g w).card ≤ 1)
    (hf : g f = (l,r)) (hd : d ∈ star g l) (he : e ∈ star g r) (v : V) :
    (star g v ∩ {f,d,e}).card ≤ 2 := by
  have hne : l ≠ r := by simpa [hf] using hl f
  have hfl : f ∈ star g l := by rw [star_iff hl,hf]; simp
  have hfr : f ∈ star g r := by rw [star_iff hl,hf]; simp
  by_cases hv : f ∈ star g v
  · rw [star_iff hl,hf] at hv
    rcases hv with h|h
    · have hsub : star g v ∩ {f,d,e} ⊆ insert d (star g v ∩ star g r) := by
        intro a ha
        obtain ⟨hav,h⟩ := mem_inter.mp ha
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> simp [hav,hfr,he]
      have ht := (card_le_card hsub).trans (card_insert_le _ _)
      have := hs v r (h.symm.trans_ne hne)
      omega
    have hsub : star g v ∩ {f,d,e} ⊆ insert e (star g v ∩ star g l) := by
      intro a ha
      obtain ⟨hav,h⟩ := mem_inter.mp ha
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> simp [hav,hfl,hd]
    have ht := (card_le_card hsub).trans (card_insert_le _ _)
    have := hs v l (h.symm.trans_ne hne.symm)
    omega
  have hsub : star g v ∩ {f,d,e} ⊆ ({d,e} : Finset E) := by
    intro a ha
    exact (mem_insert.mp (mem_inter.mp ha).2).resolve_left
      (fun h => hv (h ▸ (mem_inter.mp ha).1))
  exact (card_le_card hsub).trans (by simpa using card_insert_le d ({e} : Finset E))

private theorem odd_without_edge (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hf : g f = (l,r))
    (hd : d ∈ star g l) (he : e ∈ star g r) (hu : f ∉ star g u) :
    ∃ L : Finset E, Disjoint L (star g u) ∧ Disjoint L {f,d,e} ∧
      ∀ v, v ≠ u → Odd (L ∩ star g v).card ∨
        (L ∩ star g v = ∅ ∧ ({f} ∩ star g v).Nonempty) := by
  have hs := h6.simple hg hn
  have hlu : l ≠ u := fun h => hu ((star_iff hl).mpr (.inl (by rw [hf,h])))
  have hfl : f ∈ star g l := (star_iff hl).mpr (.inl (by rw [hf]))
  have hmiss {L A : Finset E} {S : Finset V} (hL : L ⊆ inside g S \ A)
      (x : V) (hx : x ∉ S) : Disjoint L (star g x) := by
    refine disjoint_left.mpr fun a ha hk => ?_
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_sdiff.mp (hL ha)).1
    rcases (star_iff hl).mp hk with h|h
    · exact hx (h ▸ h₁)
    exact hx (h ▸ h₂)
  by_cases hh : Even (Fintype.card V - 1)
  · let S := univ.erase u
    have hx : u ∉ S := by simp [S]
    have hsize : S.card = Fintype.card V - 1 := by simp [S]
    have hb : border g S = star g u := by ext a; simp [S,star]; tauto
    obtain ⟨L,hL,ho⟩ := odd_subset (U := S) (A := {f,d,e}) hg hl h6
      (fun h => hx (h ▸ mem_univ _)) (by omega) (hsize.symm ▸ hh) (.inr ⟨by
        rw [hb,hg.degree]
        have := card_insert_le f ({d,e} : Finset E)
        have ht := card_insert_le d ({e} : Finset E)
        rw [card_singleton] at ht
        omega,by
        intro v hv hsub
        have hv' := (mem_erase.mp hv).1
        rw [hb] at hsub
        have h := inter_eq_left.mpr hsub
        rw [inter_union_distrib_left] at h
        have ht := card_union_le (star g v ∩ star g u) (star g v ∩ {f,d,e})
        rw [h,hg.degree] at ht
        have := hs v u hv'
        have := degree_mates hl hs hf hd he v
        omega⟩)
    exact ⟨L,hmiss hL u hx,disjoint_left.mpr fun _ h => (mem_sdiff.mp (hL h)).2,
      fun v hv => .inl (ho v (by simp [S,hv]))⟩
  let S : Finset V := ({u,l} : Finset V)ᶜ
  have hx : u ∉ S := by simp [S]
  have hy : l ∉ S := by simp [S]
  have hsize : S.card = Fintype.card V - 2 := by unfold S; rw [card_compl,card_pair hlu.symm]
  have hb : border g S ⊆ star g u ∪ star g l := by
    intro a ha
    simp [S] at ha
    simp only [mem_union,star_iff hl]
    tauto
  have hk : 5 ≤ Fintype.card V := by
    obtain ⟨p,hp,hp'⟩ := number_star _ (hg.degree u)
    obtain ⟨t,ht⟩ := arms_of_simple hs hp hp'
    have h := Fintype.card_le_of_injective t ht.simple
    simp [Rest] at h
    omega
  obtain ⟨L,hL,ho⟩ := odd_subset (U := S) (A := {e}) hg hl h6
    (fun h => hx (h ▸ mem_univ _)) (by omega)
    (by rw [Nat.even_iff] at hh ⊢; omega) (.inr ⟨by
      have := (card_le_card hb).trans (card_union_le _ _)
      rw [hg.degree,hg.degree] at this
      rw [card_singleton]
      omega,by
      intro v hv hsub
      simp [S] at hv
      have h' := hsub.trans (union_subset_union hb (Subset.refl _))
      have h := inter_eq_left.mpr h'
      rw [inter_union_distrib_left,inter_union_distrib_left] at h
      have ht := card_union_le (star g v ∩ star g u ∪ star g v ∩ star g l)
        (star g v ∩ {e})
      rw [h,hg.degree] at ht
      have := card_union_le (star g v ∩ star g u) (star g v ∩ star g l)
      have := hs v u hv.1
      have := hs v l hv.2
      have := (card_le_card (inter_subset_right (s₁ := star g v) (s₂ := {e}))).trans_eq
        (card_singleton e)
      omega⟩)
  have hl' := hmiss hL l hy
  refine ⟨L,hmiss hL u hx,?_,fun v hv => ?_⟩
  · refine disjoint_left.mpr fun a ha hmem => ?_
    simp only [mem_insert,mem_singleton] at hmem
    rcases hmem with rfl|rfl|rfl
    · exact disjoint_left.mp hl' ha hfl
    · exact disjoint_left.mp hl' ha hd
    exact (mem_sdiff.mp (hL ha)).2 (mem_singleton_self _)
  by_cases h : v = l
  · subst v
    exact .inr ⟨disjoint_iff_inter_eq_empty.mp hl',f,mem_inter.mpr ⟨mem_singleton_self _,hfl⟩⟩
  exact .inl (ho v (by simp [S,hv,h]))


/-- Omit exactly one comparison edge. The other has frequency two thirds.
Keep the root frequencies at two thirds on all its other edges. -/
theorem comparison_rates (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (he : e ∈ star g u) (hf : f ∉ star g u) (s : Fin 4) :
    let d := if s = 0 then e else f
    let a := if s = 0 then f else e
    ∃ p : E → ℕ, (∀ e, p e ≤ 2) ∧ (∀ e ∉ ({d} : Finset E), 1 ≤ p e) ∧
      (∀ t ∈ star g u, p t = if t ∈ ({d} : Finset E) then 0 else 2) ∧
      p d = 0 ∧ p a = 2 ∧
      (∀ v, PairTriangle 3 p (M v) 2 ∧ PairTriangle 3 p (star g v \ M v) 2) ∧
      ∀ v, v ≠ u →
        (Odd (∑ e ∈ star g v, p e) ∨ ∀ e ∈ star g v, Even (p e)) ∧
        (∑ e ∈ M v, p e) ≠ ∑ e ∈ star g v \ M v, p e := by
  have h₁ (b : E) : ¬ M u ⊆ {b} := by
    intro h
    have := card_le_card h
    rw [(hm u).2,card_singleton] at this
    omega
  have h₂ (b : E) : ¬ star g u \ M u ⊆ {b} := by
    intro h
    have := card_le_card h
    rw [card_sdiff (hm u).1,hg.degree,(hm u).2,card_singleton] at this
    omega
  by_cases h : s = 0
  · simp only [if_pos h]
    obtain ⟨p,hp,ho,hr,hz,hh,ht,hv⟩ := odd_rates hg hl h6 hn hm
      (singleton_subset_iff.mpr he) (singleton_nonempty _) {f} (by simp) (h₁ _) (h₂ _)
    exact ⟨p,hp,ho,hr,hz _ (mem_singleton_self _),
      hh _ (mem_singleton_self _) (fun k => hf (mem_singleton.mp k ▸ he)),ht,hv⟩
  simp only [if_neg h]
  obtain ⟨l,r,hfr⟩ : ∃ l r, g f = (l,r) := ⟨_,_,rfl⟩
  obtain ⟨b,hb,hbm⟩ := one_mate hg (hm l)
    (show f ∈ star g l by simp [star_iff hl,hfr])
  obtain ⟨c,hc,hcm⟩ := one_mate hg (hm r)
    (show f ∈ star g r by simp [star_iff hl,hfr])
  obtain ⟨L,hL,hdis,hodd⟩ := odd_without_edge hg hl h6 hn hfr hb hc hf
  have hcard (v : V) (_ : v ≠ u) : (({f} : Finset E) ∩ star g v).card ≤ 1 :=
    (card_le_card inter_subset_left).trans_eq (card_singleton _)
  obtain ⟨p,hp,ho,hr,hz,hh,ht,hv⟩ := rates_of_odd (R := {e}) (J := ∅) hg hm hcard
    (h₁ f) (h₂ f) hL (hL.mono_right (singleton_subset_iff.mpr he))
    (hdis.mono_right (by simp)) (by
      intro v _ B hB d hd hdB a ha hne
      have hd' := mem_singleton.mp hd
      subst d
      have hfv : f ∈ star g v := by
        rcases hB with rfl|rfl
        · exact (hm v).1 hdB
        exact (mem_sdiff.mp hdB).1
      apply disjoint_right.mp hdis
      rw [star_iff hl,hfr] at hfv
      rcases hfv with h|h
      · change l = v at h
        subst v
        rw [hbm B hB hdB] at ha
        simp [hne] at ha
        simp [ha]
      change r = v at h
      subst v
      rw [hcm B hB hdB] at ha
      simp [hne] at ha
      simp [ha]) (by simpa only [not_mem_empty,not_false_eq_true,true_implies] using hodd)
  exact ⟨p,hp,ho,hr,hz _ (mem_singleton_self _),
    hh _ (mem_singleton_self _) (fun k => hf (mem_singleton.mp k ▸ he)),ht,by simpa only [not_mem_empty,not_false_eq_true,true_implies] using hv⟩

#print axioms comparison_rates
end
end RailBridge.Paired
