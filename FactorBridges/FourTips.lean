import CoreFour
import FourComplements

/-!
# Four vertices of degree four

A cut of size four must meet the specified set on both sides.
If it contains only one specified vertex on a side, that side must be a singleton.
One specified vertex must have at most one edge to each of the other three.
-/

namespace RailBridge.FactorBridges
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

private lemma cut_sum (u : V) (U : Finset V) (hu : u ∉ U) :
    (border g U).card + (border g ({u}ᶜ \ U)).card =
      2 * (inside g {u}ᶜ ∩ border g U).card + (border g {u}).card := by
  have hc (S : Finset E) : S.card = ∑ e : E, if e ∈ S then 1 else 0 := by
    simp
  rw [hc (border g U), hc (border g _), hc (inside _ _ ∩ _), hc (border _ _),
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [mem_border, mem_inter, mem_inside, mem_sdiff, mem_compl, mem_singleton]
  by_cases hx : (g e).1 = u <;> by_cases hy : (g e).2 = u <;>
    simp [hx,hy,hu] <;> split_ifs <;> first | decide | tauto

private lemma singleton_inside {u v : V} (hne : v ≠ u)
    (hp : (border g {v} ∩ border g {u}).card ≤ 1) :
    (border g {v}).card ≤ (inside g {u}ᶜ ∩ border g {v}).card + 1 := by
  have hx : border g {v} ⊆ (inside g {u}ᶜ ∩ border g {v}) ∪ (border g {v} ∩ border g {u}) := by
    intro e he
    apply mem_union.mpr
    by_cases hh : e ∈ border g {u}
    · exact Or.inr (mem_inter.mpr ⟨he,hh⟩)
    refine Or.inl (mem_inter.mpr ⟨?_,he⟩)
    simp only [mem_border, mem_singleton, not_not] at he hh
    simp only [mem_inside, mem_compl, mem_singleton]
    have h : (g e).1 ≠ u := fun h => he (iff_of_false
      (fun h' => hne (h'.symm.trans h)) (fun h' => hne (h'.symm.trans (hh.mp h))))
    exact ⟨h,fun h' => h (hh.mpr h')⟩
  exact (card_le_card hx).trans ((card_union_le _ _).trans (Nat.add_le_add_left hp _))

/-- Four exceptional vertices suffice when a side with only one of them
has no other vertex. Other small cuts can split the four in pairs. -/
theorem four_tips (he : EvenState g univ) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (T : Finset V) (ht : T.card = 4) (u : V) (hu : u ∈ T)
    (hd : (border g {u}).card = 4)
    (hp : ∀ v ∈ T, v ≠ u → (border g {v} ∩ border g {u}).card ≤ 1)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (h6 : ∀ U : Finset V, U.Nonempty → U ≠ univ → (border g U).card < 6 →
      (U ∩ T).card ≤ 1 → ∃ v ∈ T, U = {v}) :
    ∃ S : Finset E, Connected g S ∧ EvenState g S ∧ Connected g Sᶜ ∧ EvenState g Sᶜ := by
  let K : Finset V := {u}ᶜ
  let a := fun v => if v ∈ T then 1 else 0
  have sa (U : Finset V) : ∑ v ∈ U, a v = (U ∩ T).card := by simp [a,sum_boole]
  have hK : (K ∩ T).card = 3 := by
    rw [show K ∩ T = T.erase u by ext; simp [K, and_comm],card_erase_of_mem hu,ht]
  have hk : K.Nonempty := (card_pos.mp (show 0 < (K ∩ T).card by omega)).mono inter_subset_left
  have no (U : Finset V) (hn : U.Nonempty) (hs : U ⊂ K) (hz : ∑ v ∈ U, a v = 0)
      (W : Finset V) (hw : W ∩ K = U) : 6 ≤ (border g W).card := by
    have hnw : W.Nonempty := hn.mono (hw ▸ inter_subset_left)
    have hne : W ≠ univ := by
      rintro rfl
      exact hs.ne (by simpa using hw.symm)
    have hsub : W ∩ T ⊆ {u} := by
      rw [sa, card_eq_zero] at hz
      intro v hv
      by_contra h
      have hmem : v ∈ U ∩ T := mem_inter.mpr ⟨hw ▸ mem_inter.mpr
        ⟨(mem_inter.mp hv).1,mem_compl.mpr h⟩,(mem_inter.mp hv).2⟩
      simp [hz] at hmem
    by_contra! hh
    obtain ⟨v,hv,rfl⟩ := h6 _ hnw hne hh (by simpa using card_le_card hsub)
    obtain rfl : v = u := mem_singleton.mp (hsub (mem_inter.mpr ⟨mem_singleton_self _,hv⟩))
    simp [← hw,K] at hn
  apply core_four_marked K hk he _ _ a (by rw [sa,hK]; decide) (by rw [sa,hK])
  · intro U hn hs
    have hu' : u ∉ U := fun h => (mem_compl.mp (hs.subset h)) (mem_singleton_self u)
    have hcp : (K \ U).Nonempty := by
      obtain ⟨v,hv,h⟩ := exists_of_ssubset hs
      exact ⟨v,mem_sdiff.mpr ⟨hv,h⟩⟩
    have htU : U ≠ univ := fun h => hu' (h.symm ▸ mem_univ _)
    have hb := h4 U hn htU
    have hb' := h4 (K \ U) hcp (by simp [K,ne_eq]; intro h; have : u ∈ K \ U := h.symm ▸ mem_univ u; simp [K] at this)
    have heq : (border g U).card + (border g (K \ U)).card =
        2 * (inside g K ∩ border g U).card + 4 := (cut_sum u U hu').trans (by rw [hd])
    by_cases hzero : ∑ v ∈ U, a v = 0
    · have hwu := no U hn hs hzero U (inter_eq_left.mpr hs.subset)
      have hwt := no U hn hs hzero (insert u U) (by
        ext v
        simp only [K, mem_inter, mem_insert, mem_compl, mem_singleton]
        have hv : v ∈ U → v ≠ u := by rintro hv rfl; contradiction
        tauto)
      rw [show border g (insert u U) = border g (K \ U) by
        ext; simp only [K,mem_border,mem_insert,mem_sdiff,mem_compl,mem_singleton]; tauto] at hwt
      omega
    by_cases hbig : 2 ≤ ∑ v ∈ U, a v
    · omega
    right
    by_cases hcut : 6 ≤ (border g U).card
    · omega
    obtain ⟨v,hv,rfl⟩ := h6 U hn htU (by omega) (by rw [← sa]; omega)
    have hne : v ≠ u := by rintro rfl; simp at hu'
    have := singleton_inside (g := g) hne (hp v hv hne)
    change (border g {v}).card ≤ (inside g K ∩ border g {v}).card + 1 at this
    omega
  · exact fun U hn hs hz W hw => (by have := no U hn hs hz W hw; omega)
  · intro e
    simp only [K,mem_compl,mem_singleton]
    exact or_iff_not_imp_left.mpr fun h => fun h' => hl e ((not_not.mp h).trans h'.symm)
  · intro v hv
    simpa [K,show v = u by simpa [K] using hv] using hd

#print axioms four_tips

end
end RailBridge.FactorBridges
