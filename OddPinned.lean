import OddParts
import OddInterior

/-!
# Local rates with a prescribed split distribution at a second vertex

Omit one edge at the second vertex. Give its three other edges frequency
two thirds. Parity then forces the three splits with equal probability.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u t : V} {e f : E} {D : Finset E} {M : V → Finset E}

theorem pinned_rates (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (ht : t ≠ u) (hs : D ⊆ star g u ∪ star g t) (hc : D.card ≤ 2)
    (hd : ∀ v, v ≠ u → (D ∩ star g v).card ≤ 1) (hp : (D ∩ star g t).card = 1)
    (hr : ¬ M u ⊆ D) (hr' : ¬ star g u \ M u ⊆ D) :
    ∃ J : Finset V, J.card ≤ 2 ∧ ∃ p : E → ℕ,
      (∀ a, p a ≤ 2) ∧ (∀ a ∉ D, 1 ≤ p a) ∧
      (∀ a ∈ star g u ∪ star g t, p a = if a ∈ D then 0 else 2) ∧
      (∀ v, PairTriangle 3 p (M v) 2 ∧ PairTriangle 3 p (star g v \ M v) 2) ∧
      ∀ v, v ≠ u →
        (Odd (∑ a ∈ star g v, p a) ∨ ∀ a ∈ star g v, Even (p a)) ∧
        (v ∉ J → (∑ a ∈ M v, p a) ≠ ∑ a ∈ star g v \ M v, p a) := by
  let U := ({u,t} : Finset V)ᶜ
  have hmate (d : E) : ∃ b : E, d ∈ D → ∀ v ∈ U, ∀ B : Finset E,
      B = M v ∨ B = star g v \ M v → d ∈ B → B = {d,b} := by
    by_cases h : ∃ w ∈ U, d ∈ star g w
    · obtain ⟨w,hw,hw'⟩ := h
      obtain ⟨b,_,hb⟩ := one_mate hg (hm w) hw'
      refine ⟨b,fun hdd v hv B hB hdb => ?_⟩
      have hv' : d ∈ star g v := by
        rcases hB with rfl|rfl
        · exact (hm v).1 hdb
        exact (mem_sdiff.mp hdb).1
      have hwv : w = v := by
        have h' := hs hdd
        simp only [mem_union,star_iff hl] at h' hw' hv'
        simp [U] at hw hv
        rcases hw' with h|h <;> rcases hv' with k|k <;> subst w v <;> tauto
      subst v
      exact hb B hB hdb
    refine ⟨d,fun _ v hv B hB hdb => (h ⟨v,hv,?_⟩).elim⟩
    rcases hB with rfl|rfl
    · exact (hm v).1 hdb
    exact (mem_sdiff.mp hdb).1
  choose b hb using hmate
  obtain ⟨J,hju,hj,L,hL,ho⟩ := odd_outside_pair hg hl h6 hn ht (show U = _ from rfl)
    (card_image_le (f := b) |>.trans hc)
  have hdis (v : V) (hv : v ∉ U \ J) : Disjoint L (star g v) := by
    refine disjoint_left.mpr fun a ha he => ?_
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_sdiff.mp (hL ha)).1
    rcases (star_iff hl).mp he with h|h
    · exact hv (h ▸ h₁)
    exact hv (h ▸ h₂)
  have h₁ := hdis u (by simp [U])
  have h₂ := hdis t (by simp [U])
  obtain ⟨p,hp',ha,hu,hz,ht',htri,hod⟩ :=
    rates_of_odd (R := star g t) (J := J) hg hm hd hr hr' h₁ h₂
      ((disjoint_union_right.mpr ⟨h₁,h₂⟩).mono_right hs) (by
        intro v hv B hB d hdd hdb a hab hne
        by_cases hvt : v = t
        · subst v
          apply disjoint_right.mp h₂
          rcases hB with rfl|rfl
          · exact (hm t).1 hab
          exact (mem_sdiff.mp hab).1
        rw [hb d hdd v (by simp [U,hv,hvt]) B hB hdb,mem_insert,mem_singleton] at hab
        rw [hab.resolve_left hne]
        exact fun h => (mem_sdiff.mp (hL h)).2 (mem_image_of_mem b hdd)) (by
        intro v hv
        by_cases hv' : v ∈ U \ J
        · exact .inl (ho v hv')
        refine .inr ⟨disjoint_iff_inter_eq_empty.mp (hdis v hv'),fun h => ?_⟩
        have heq : v = t := by
          refine by_contra fun hh => ?_
          exact hv' (mem_sdiff.mpr ⟨by simp [U,hv,hh],h⟩)
        rw [heq]
        exact card_pos.mp (by omega))
  refine ⟨J,hj,p,hp',ha,fun a hm' => ?_,htri,hod⟩
  rcases mem_union.mp hm' with h|h
  · exact hu a h
  split
  · exact hz a ‹_›
  exact ht' a h ‹_›

/-- Omit exactly one comparison edge. The root loses either one edge
for three different splits, or zero or two for a repeated split. -/
theorem pinned_omissions (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) {B : Finset E}
    (hm : B ⊆ star g u) (hb : B.card = 2)
    (he : e ∈ star g u) (het : e ∉ star g t) (hf : f ∈ star g t) (s : Fin 4) :
    ∃ D : Finset E, D ⊆ star g u ∪ star g t ∧ D.card ≤ 2 ∧
      (∀ v, v ≠ u → (D ∩ star g v).card ≤ 1) ∧ (D ∩ star g t).card = 1 ∧
      (¬ B ⊆ D) ∧ (¬ star g u \ B ⊆ D) ∧
      ((star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
        (s ≠ 0 ∧ (star g u ∩ D).card = 2)) ∧
      ((e ∈ D ∧ f ∉ D ∧ s = 0) ∨ (e ∉ D ∧ f ∈ D)) := by
  have ht : t ≠ u := by rintro rfl; exact het he
  have hef : e ≠ f := by rintro rfl; exact het hf
  have hb' : (star g u \ B).card = 2 := by rw [card_sdiff hm,hg.degree,hb]
  have hs := h6.simple hg hn
  by_cases h : f ∈ star g u ↔ s = 0
  · refine ⟨{f},by simp [hf],by simp,fun v _ =>
      (card_le_card inter_subset_left).trans_eq (card_singleton _),by simp [hf],?_,?_,
      .inl ?_,.inr (by simp [hef])⟩
    · intro h'
      have := card_le_card h'
      rw [hb,card_singleton] at this
      omega
    · intro h'
      have := card_le_card h'
      rw [hb',card_singleton] at this
      omega
    by_cases h' : s = 0
    · simp [h',h.mpr h']
    simp [h',mt h.mp h']
  by_cases hr : f ∈ star g u
  · have h : s ≠ 0 := fun hz => h (iff_of_true hr hz)
    let T := if f ∈ B then star g u \ B else B
    have hT : T ⊆ star g u ∧ T.card = 2 := by
      unfold T
      split
      · exact ⟨sdiff_subset,hb'⟩
      exact ⟨hm,hb⟩
    obtain ⟨a,ha,hae⟩ := exists_mem_not_mem_of_card_lt_card
      (show ({e} : Finset E).card < T.card by rw [card_singleton,hT.2]; decide)
    have hau := hT.1 ha
    have hfa : f ≠ a := by
      rintro rfl
      by_cases h' : f ∈ B <;> simp [T,h'] at ha
    have hD : ({f,a} : Finset E) ⊆ star g u := by simp [insert_subset_iff,hr,hau]
    have hsmall (v : V) (hv : v ≠ u) := (card_le_card
      (inter_subset_inter hD (Subset.refl (star g v)))).trans (hs u v hv.symm)
    have hcard : ({f,a} : Finset E).card = 2 := card_pair hfa
    refine ⟨{f,a},hD.trans subset_union_left,hcard.le,hsmall,?_,?_,?_,
      .inr ⟨h,by rw [inter_eq_right.mpr hD,hcard]⟩,.inr (by simp [hef,Ne.symm (mt mem_singleton.mpr hae)])⟩
    · have := hsmall t ht
      have := card_pos.mpr (show (({f,a} : Finset E) ∩ star g t).Nonempty from
        ⟨f,mem_inter.mpr ⟨mem_insert_self _ _,hf⟩⟩)
      omega
    · intro h'
      have heq := eq_of_subset_of_card_le h' (by rw [hb,hcard])
      have hfb : f ∈ B := heq.symm ▸ mem_insert_self _ _
      rw [show T = _ from if_pos hfb] at ha
      exact (mem_sdiff.mp ha).2 (by rw [heq]; simp)
    intro h'
    have heq := eq_of_subset_of_card_le h' (by rw [hb',hcard])
    have hfb : f ∉ B := (mem_sdiff.mp (show f ∈ star g u \ B by rw [heq]; simp)).2
    rw [show T = _ from if_neg hfb] at ha
    exact (mem_sdiff.mp (show a ∈ star g u \ B by rw [heq]; simp)).2 ha
  have h : s = 0 := by_contra fun hz => h (iff_of_false hr hz)
  obtain ⟨v,hv,hve⟩ : ∃ v, v ≠ t ∧ ∀ w, w ≠ u → e ∈ star g w → w = v := by
    have he' := (star_iff hl).mp he
    rw [star_iff hl] at het
    rcases he' with h'|h'
    · exact ⟨(g e).2,fun h => het (.inr h),fun w hw hew =>
        ((star_iff hl).mp hew |>.resolve_left (fun k => hw (k.symm.trans h'))).symm⟩
    exact ⟨(g e).1,fun h => het (.inl h),fun w hw hew =>
      ((star_iff hl).mp hew |>.resolve_right (fun k => hw (k.symm.trans h'))).symm⟩
  let Z := insert f (star g t ∩ star g u ∪ star g t ∩ star g v)
  have hlt : Z.card < (star g t).card := by
    have := card_insert_le f (star g t ∩ star g u ∪ star g t ∩ star g v)
    have := card_union_le (star g t ∩ star g u) (star g t ∩ star g v)
    have := hs t u ht
    have := hs t v hv.symm
    rw [hg.degree]
    unfold Z
    omega
  obtain ⟨d,hd,hd'⟩ := exists_mem_not_mem_of_card_lt_card hlt
  simp [Z,hd] at hd'
  have hset : star g u ∩ {e,d} = {e} := by
    ext a
    by_cases h' : a = d
    · subst a
      simp [hd'.2.1,show d ≠ e from fun k => het (k ▸ hd)]
    simp [h']
    exact fun h => h.symm ▸ he
  refine ⟨{e,d},by simp [insert_subset_iff,he,hd],by simpa using card_insert_le e {d},
    fun w hw => ?_,?_,?_,?_,.inl (by rw [hset,card_singleton,if_pos h]),
    .inl ⟨mem_insert_self _ _,by simp [hef.symm,Ne.symm hd'.1],h⟩⟩
  · by_cases h' : e ∈ star g w
    · rw [hve w hw h']
      have hsub : ({e,d} : Finset E) ∩ star g v ⊆ {e} := by
        intro a ha
        obtain ⟨ha',hav⟩ := mem_inter.mp ha
        rcases mem_insert.mp ha' with rfl|h''
        · simp
        exact (hd'.2.2 (mem_singleton.mp h'' ▸ hav)).elim
      exact (card_le_card hsub).trans_eq (card_singleton _)
    have hsub : ({e,d} : Finset E) ∩ star g w ⊆ {d} :=
      fun a ha => (mem_insert.mp (mem_inter.mp ha).1).resolve_left
        (fun k => h' (k ▸ (mem_inter.mp ha).2))
    exact (card_le_card hsub).trans_eq (card_singleton _)
  · rw [insert_inter_of_not_mem het,singleton_inter_of_mem hd,card_singleton]
  · intro h'
    have := card_le_card (subset_inter hm h')
    rw [hset,card_singleton,hb] at this
    omega
  intro h'
  have := card_le_card (subset_inter sdiff_subset h')
  rw [hset,card_singleton,hb'] at this
  omega

#print axioms pinned_rates
#print axioms pinned_omissions
end
end RailBridge.Paired
