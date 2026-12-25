import TreeOutside

/-!
# At least four edges above a price threshold

Three edges can disconnect the interior only at a single vertex.
Every repair of such a cut forces agreement across its whole star.
A marked pair at the vertex excludes this repair rate.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → Option V × Option V} {w : E → ℝ}
    {c : (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {ρ : ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}

/-- A single separated pair per vertex excludes every nonempty
level of at most three edges, even if its other prices vanish. -/
theorem BalancedTest.level_four (h : BalancedTest g none r s w c ρ p x H)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V))
    (hm : ∀ v, ∃ a ∈ star g (some v), ∃ b ∈ star g (some v), 2/3 ≤ sep p x a b)
    (o : V) {t : ℝ} (ht : 0 ≤ t) {P : Finset E}
    (hp : ∀ d, d ∈ P ↔ t < w d) (hne : P.Nonempty) : 4 ≤ P.card := by
  by_contra! hsmall
  let G := interior g o
  have hh (A) : Connected G A ↔ Away g none A :=
    ⟨away_of_interior,fun h' => h'.interior o⟩
  have eq (z : V → Bool) {e : E} (he : z (G e).1 ≠ z (G e).2)
      (hz : ∀ d ∈ Pᶜ, z (G d).1 = z (G d).2) :
      ∃ v, P = border G {v} ∧ ∀ d ∈ P, z (G d).1 ≠ z (G d).2 := by
    let U := univ.filter fun a => z a = z (G e).1
    have hu : U.Nonempty := ⟨(G e).1,by simp [U]⟩
    have hv : Uᶜ.Nonempty := ⟨(G e).2,by simp [U,Ne.symm he]⟩
    have hcut (d) (hd : d ∈ border G U) : z (G d).1 ≠ z (G d).2 := by
      intro h'
      exact (mem_border.mp hd) (by simp [U,h'])
    have hsub : border G U ⊆ P :=
      fun d hd => by_contra fun h' => hcut d hd (hz d (mem_compl.mpr h'))
    have hb : border G U = P := eq_of_subset_of_card_le hsub
      ((show P.card ≤ 3 by omega).trans (interior_three hg h6 (h6.simple hg hn) o U hu hv))
    obtain ⟨v,hh'⟩ := interior_singleton hg h6 hu hv (o := o) (by rw [hb]; omega)
    exact ⟨v,hb.symm.trans hh',by rw [← hb]; exact hcut⟩
  have hs (d) (hd : d ∈ P) : Spans G (insert d Pᶜ) P := by
    intro z hz e he
    by_contra h'
    obtain ⟨_,_,hP⟩ := eq z h' (fun a ha => hz _ (mem_insert_of_mem ha))
    exact hP d hd (hz _ (mem_insert_self d _))
  obtain ⟨e,he⟩ := hne
  obtain ⟨z,hz,hz'⟩ := (h.sparse hh).cut (ht.trans_lt ((hp _).mp he))
  obtain ⟨v,hv,_⟩ := eq z hz (fun d hd => hz' d
    ((not_lt.mp (mt (hp d).mpr (mem_compl.mp hd))).trans_lt ((hp e).mp he)))
  obtain ⟨a,ha,b,hb,hsep⟩ := hm v
  have hmono := monoMass.sep_le (Q := P) (d := a) (e := b) h.mass.1 h.mass.2
    (fun i c hc => by
      rw [hv] at hc
      have he' := singleton_forced hg (h6.simple hg hn) (h.even i) hc
      exact (he' _ ha).trans (he' _ hb).symm)
  have hle : ρ * P.card ≤ monoMass p x P := by
    refine (h.bundle hh ht hp Subset.rfl hs he).trans (sum_le_sum fun i _ => ?_)
    split
    · next h' => rw [if_pos (show ∃ c, ∀ d ∈ P, x i d = c from ⟨_,h'⟩)]
    split <;> first | exact le_rfl | exact h.mass.1 _
  have hU : ({v} : Finset V)ᶜ.Nonempty := by
    rw [← card_pos,card_compl,card_singleton]
    rw [Fintype.card_option] at hn
    omega
  have hcard : 3 ≤ (P.card : ℝ) := by
    rw [hv]
    exact_mod_cast interior_three hg h6 (h6.simple hg hn) o {v} (singleton_nonempty _) hU
  nlinarith only [h.high,hcard,hsep,hmono,hle]

/-- A sixth of each level lies outside a minimum tree and
two more edges. Root edges have zero price. -/
theorem BalancedTest.tree_two_extra (h : BalancedTest g none r s w c ρ p x H)
    (hg : Quartic g) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V))
    (hm : ∀ v, ∃ a ∈ star g (some v), ∃ b ∈ star g (some v), 2/3 ≤ sep p x a b)
    (o : V) {F K : Finset E} (hF : Connected (interior g o) F)
    (hf : fee (interior g o) w ∅ = ∑ d ∈ F, w d) (hK : K.card ≤ 2)
    (t : ℝ) (P : Finset E) (ht : 0 ≤ t) (hp : ∀ d, d ∈ P ↔ t < w d) :
    P.card ≤ 6 * (P \ (F ∪ K ∪ star g none)).card := by
  by_cases he : P.Nonempty
  · letI : Nonempty V := ⟨o⟩
    have h4 := h.level_four hg h6 hn hm o ht hp he
    have h3 := extra_rank h hg h6 hn o ht hp he
    have h2 : 2 * repairRank (interior g o) ∅ P ≤ P.card := by
      exact_mod_cast interior_rank_half hg o P
    rw [tree_level (interior_connected hg o) hF hf ht hp] at h2 h3
    have hsub : P ∩ (F ∪ K ∪ star g none) ⊆ F ∩ P ∪ K := by
      intro a ha
      obtain ⟨ha,ha'⟩ := mem_inter.mp ha
      rcases mem_union.mp ha' with ha'|ha'
      · exact (mem_union.mp ha').imp (fun h' => mem_inter.mpr ⟨h',ha⟩) id |>.elim
          (fun h' => mem_union_left _ h') (fun h' => mem_union_right _ h')
      have hz := ht.trans_lt ((hp _).mp ha)
      rw [h.root_free a ha'] at hz
      exact (lt_irrefl _ hz).elim
    have hb := (card_le_card hsub).trans (card_union_le _ _)
    have := card_sdiff_add_card_inter P (F ∪ K ∪ star g none)
    omega
  simp [not_nonempty_iff_eq_empty.mp he]

#print axioms BalancedTest.level_four
#print axioms BalancedTest.tree_two_extra
end
end RailBridge.Paired
