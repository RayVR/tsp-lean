import TriangleAway
import TriangleRemote
import TriangleDistinct
import TriangleThreeCut

/-!
# Root structure of a three-edge cut

A cut of three labels with no color change on other labels puts the root in the matching.
Each triangle at the root then changes color between its two other labels.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem remote_root_false {R : Equiv.Perm (I × Bool)}
    (htri : ∀ p, R (R (R p)) = p) (r : I) (b : Bool) :
    remote R r (r, b) = false ∧
      remote R r (R (r, b)) = false ∧
      remote R r (R (R (r, b))) = false := by
  have h0 : remote R r (r, b) = false := by simp [remote]
  have h1 : remote R r (R (r, b)) = false := by rw [remote_eq htri, h0]
  have h2 : remote R r (R (R (r, b))) = false := by rw [remote_eq htri, h1]
  exact ⟨h0, h1, h2⟩

omit [Fintype I] in
private theorem away_root_false {R : Equiv.Perm (I × Bool)}
    (htri : ∀ p, R (R (R p)) = p) (r : I) (z : I → Bool) (b : Bool) :
    away R r z (r, b) = false ∧
      away R r z (R (r, b)) = false ∧
      away R r z (R (R (r, b))) = false := by
  obtain ⟨h0, h1, h2⟩ := remote_root_false htri r b
  exact ⟨by simp [away, h0], by simp [away, h1], by simp [away, h2]⟩

omit [Fintype I] in
private theorem root_touch_of_not_remote {R : Equiv.Perm (I × Bool)}
    (htri : ∀ p, R (R (R p)) = p) {r : I} {p : I × Bool}
    (hpr : p.1 ≠ r) (hrem : remote R r p = false) :
    ∃ c : Bool, p = R (r, c) ∨ p = R (R (r, c)) := by
  have hhit : (R p).1 = r ∨ (R (R p)).1 = r := by
    by_contra hn
    push_neg at hn
    have ht : remote R r p = true := by simp [remote, hpr, hn.1, hn.2]
    rw [ht] at hrem
    cases hrem
  rcases hhit with h | h
  · refine ⟨(R p).2, Or.inr ?_⟩
    have hRp : (r, (R p).2) = R p := Prod.ext h.symm rfl
    rw [hRp, htri]
  · refine ⟨(R (R p)).2, Or.inl ?_⟩
    have hRRp : (r, (R (R p)).2) = R (R p) := Prod.ext h.symm rfl
    rw [hRRp, htri]

omit [Fintype I] in
private theorem unmarked_sep_props {R : Equiv.Perm (I × Bool)} {E : Finset I}
    (htri : ∀ p, R (R (R p)) = p) (hE : Matching R E)
    {r : I} {o z : I → Bool}
    (hz : ∀ p, remote R r p = true → oddBit R E o p = true → z p.1 = z (R p).1)
    {u : I} (huS : away R r z (u, false) ≠ away R r z (u, true)) (huE : u ∉ E) :
    z u = true ∧ ∃ c : Bool, u = (R (r, c)).1 ∨ u = (R (R (r, c))).1 := by
  have hur : u ≠ r := by
    intro h
    rw [h] at huS
    exact huS ((away_root_false htri r z false).1.trans (away_root_false htri r z true).1.symm)
  have hside : ∃ b : Bool, away R r z (u, b) = true ∧ away R r z (u, !b) = false := by
    cases h0 : away R r z (u, false) <;> cases h1 : away R r z (u, true)
    · exact False.elim (huS (h0.trans h1.symm))
    · exact ⟨true, h1, h0⟩
    · exact ⟨false, h0, h1⟩
    · exact False.elim (huS (h0.trans h1.symm))
  obtain ⟨b, hbt, hbf⟩ := hside
  have hrem_t : remote R r (u, b) = true := (Bool.and_eq_true_iff.mp hbt).1
  have hmaj_t : majority R z (u, b) = true := (Bool.and_eq_true_iff.mp hbt).2
  have hrem_t2 : remote R r (R (R (u, b))) = true := by
    rw [remote_eq htri, remote_eq htri, hrem_t]
  have hzu : z u = true := by
    have hc := unmarked_color htri hE (u, b) huE (hz (u, b) hrem_t) (hz (R (R (u, b))) hrem_t2)
    simpa [hmaj_t] using hc.symm
  have hrem_f : remote R r (u, !b) = false := by
    cases hrt : remote R r (u, !b)
    · rfl
    · have hrt2 : remote R r (R (R (u, !b))) = true := by
        rw [remote_eq htri, remote_eq htri, hrt]
      have hc := unmarked_color htri hE (u, !b) huE (hz (u, !b) hrt) (hz (R (R (u, !b))) hrt2)
      have hft : away R r z (u, !b) = true := by
        simp [away, hrt, hc, hzu]
      rw [hft] at hbf
      cases hbf
  obtain ⟨c, hc⟩ := root_touch_of_not_remote htri (p := (u, !b)) hur hrem_f
  refine ⟨hzu, c, ?_⟩
  rcases hc with h | h
  · exact Or.inl (congrArg Prod.fst h)
  · exact Or.inr (congrArg Prod.fst h)

private theorem not_both_root_sides_sep {R : Equiv.Perm (I × Bool)}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    {r : I} {z : I → Bool}
    (hcard : (univ.filter fun i => away R r z (i, false) ≠ away R r z (i, true)).card = 3)
    (c : Bool) :
    ¬(away R r z ((R (r, c)).1, false) ≠ away R r z ((R (r, c)).1, true) ∧
      away R r z ((R (R (r, c))).1, false) ≠ away R r z ((R (R (r, c))).1, true)) := by
  classical
  rintro ⟨he1, he2⟩
  let f : I × Bool → Bool := away R r z
  let S : Finset I := univ.filter fun i => f (i, false) ≠ f (i, true)
  let e1 : I := (R (r, c)).1
  let e2 : I := (R (R (r, c))).1
  have he1S : e1 ∈ S := mem_filter.mpr ⟨mem_univ _, he1⟩
  have he2S : e2 ∈ S := mem_filter.mpr ⟨mem_univ _, he2⟩
  have he12 : e1 ≠ e2 := hR (R (r, c))
  let g : I × Bool → Bool := fun p => decide (Same R (r, c) p) || f p
  have hg : ∀ p, g (R p) = g p := by
    intro p
    simp only [g, decide_eq_decide, same_rotates htri, away_eq htri, f]
  have hgc : g (r, c) = true := by
    simp [g, Same]
  have hgnc : g (r, !c) = false := by
    have hns : ¬Same R (r, c) (r, !c) := by
      intro hs
      have heq := congrArg Prod.snd (same_fst hR htri hs rfl)
      cases c <;> simp at heq
    have hfnc : f (r, !c) = false := (away_root_false htri r z (!c)).1
    simp [g, hns, hfnc]
  have hgn : PathSubtour.Nonconstant g := ⟨(r, c), (r, !c), by rw [hgc, hgnc]; decide⟩
  have h3g := h3 g hg hgn
  have hsub : (univ.filter fun i => g (i, false) ≠ g (i, true)) ⊆
      insert r ((S.erase e1).erase e2) := by
    intro i hi
    have hgi : g (i, false) ≠ g (i, true) := (mem_filter.mp hi).2
    by_cases hir : i = r
    · exact mem_insert.mpr (Or.inl hir)
    apply mem_insert.mpr
    right
    have hnot_side (p : I × Bool) (hsame : Same R (r, c) p) (hfp : f p = false)
        (hpS : f (p.1, false) ≠ f (p.1, true)) : i ≠ p.1 := by
      rcases p with ⟨u, b⟩
      rintro rfl
      cases b
      · have hft : f (i, true) = true := by
          cases h1 : f (i, true)
          · exact False.elim (hpS (hfp.trans h1.symm))
          · rfl
        have hg0 : g (i, false) = true := by simp [g, hsame]
        have hg1 : g (i, true) = true := by simp [g, hft]
        exact hgi (hg0.trans hg1.symm)
      · have hff : f (i, false) = true := by
          cases h0 : f (i, false)
          · exact False.elim (hpS (h0.trans hfp.symm))
          · rfl
        have hg0 : g (i, false) = true := by simp [g, hff]
        have hg1 : g (i, true) = true := by simp [g, hsame]
        exact hgi (hg0.trans hg1.symm)
    have hie1 : i ≠ e1 :=
      hnot_side (R (r, c)) (Or.inr (Or.inl rfl)) (away_root_false htri r z c).2.1 he1
    have hie2 : i ≠ e2 :=
      hnot_side (R (R (r, c))) (Or.inr (Or.inr rfl)) (away_root_false htri r z c).2.2 he2
    have hns (b : Bool) : ¬Same R (r, c) (i, b) := by
      rintro (h | h | h)
      · exact hir (congrArg Prod.fst h).symm
      · exact hie1 (congrArg Prod.fst h).symm
      · exact hie2 (congrArg Prod.fst h).symm
    have hiS : i ∈ S := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa [g, hns false, hns true] using hgi
    exact mem_erase.mpr ⟨hie2, mem_erase.mpr ⟨hie1, hiS⟩⟩
  have hle : (univ.filter fun i => g (i, false) ≠ g (i, true)).card ≤ 2 := by
    have hScard : S.card = 3 := hcard
    have he2_in : e2 ∈ S.erase e1 := mem_erase.mpr ⟨he12.symm, he2S⟩
    have hcard1 : (S.erase e1).card = 2 := by
      rw [card_erase_of_mem he1S, hScard]
    have hcard2 : ((S.erase e1).erase e2).card = 1 := by
      rw [card_erase_of_mem he2_in, hcard1]
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  omega

/-- If no crossing label touches a root triangle, the cut has four or more labels. -/
theorem four_away_of_no_contact {R : Equiv.Perm (I × Bool)} {k : ℕ}
    {D : Fin (3 * k) → Finset I} {r : I} {j : Fin (3 * k)} {o z : I → Bool}
    (htri : ∀ p, R (R (R p)) = p)
    (hd : ∀ l, Matching R (D l))
    (hfreq : ∀ i, (univ.filter fun l => i ∈ D l).card = k)
    (hz : ∀ p, remote R r p = true → oddBit R (D j) o p = true → z p.1 = z (R p).1)
    (hcut : 3 ≤ (univ.filter fun i => away R r z (i, false) ≠ away R r z (i, true)).card)
    (hfar : ∀ i, away R r z (i, false) ≠ away R r z (i, true) →
      ∀ c : Bool, i ≠ (R (r, c)).1 ∧ i ≠ (R (R (r, c))).1) :
    4 ≤ (univ.filter fun i => away R r z (i, false) ≠ away R r z (i, true)).card := by
  apply four_separated hd hfreq (away R r z) (away_eq htri r z) hcut j
  intro i hi
  by_contra hu
  obtain ⟨_, c, hc⟩ := unmarked_sep_props htri (hd j) hz hi hu
  exact hc.elim (hfar i hi c).1 (hfar i hi c).2

#print axioms four_away_of_no_contact

/-- For equality, the matching contains the root. Each root triangle has a color change. -/
theorem three_root {R : Equiv.Perm (I × Bool)} {k : ℕ}
    {D : Fin (3 * k) → Finset I} {r : I} {j : Fin (3 * k)} {o z : I → Bool}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    (hd : ∀ l, Matching R (D l))
    (hfreq : ∀ i, (univ.filter fun l => i ∈ D l).card = k)
    (hz : ∀ p, remote R r p = true → oddBit R (D j) o p = true → z p.1 = z (R p).1)
    (hcard : (univ.filter fun i => away R r z (i, false) ≠ away R r z (i, true)).card = 3)
    (hunsep : ∀ i, away R r z (i, false) = away R r z (i, true) → z i = away R r z (i, false)) :
    r ∈ D j ∧ ∀ b : Bool, z (R (r, b)).1 ≠ z (R (R (r, b))).1 := by
  let f : I × Bool → Bool := away R r z
  let S : Finset I := univ.filter fun i => f (i, false) ≠ f (i, true)
  have hf : ∀ p, f (R p) = f p := away_eq htri r z
  have hScard : S.card = 3 := hcard
  have hodd (l : Fin (3 * k)) : Odd ((S.filter fun i => i ∈ D l).card) := by
    have hp := matching_cut_parity (hd l) (fun p => (hf p).symm)
    change (S.card : ZMod 2) = ((S.filter fun i => i ∈ D l).card : ZMod 2) at hp
    apply ZMod.eq_one_iff_odd.mp
    rw [← hp, hScard]
    decide
  have hMle : (S.filter fun i => i ∈ D j).card ≤ 3 := by
    exact (card_le_card (filter_subset _ _)).trans (le_of_eq hScard)
  have hMne3 : (S.filter fun i => i ∈ D j).card ≠ 3 := by
    intro h3j
    have hsub : S ⊆ D j := by
      have heq : S.filter (fun i => i ∈ D j) = S :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [h3j, hScard])
      intro i hi
      rw [← heq] at hi
      exact (mem_filter.mp hi).2
    have h4 := four_separated hd hfreq f hf (by change 3 ≤ S.card; omega) j
      (fun i hi => hsub (mem_filter.mpr ⟨mem_univ _, hi⟩))
    change 4 ≤ S.card at h4
    omega
  have hM1 : (S.filter fun i => i ∈ D j).card = 1 := by
    obtain ⟨t, ht⟩ := hodd j
    omega
  obtain ⟨m, hmEq⟩ := card_eq_one.mp hM1
  have hmMem : m ∈ S.filter (fun i => i ∈ D j) := by rw [hmEq]; exact mem_singleton_self m
  have hmD : m ∈ D j := (mem_filter.mp hmMem).2
  have hUcard : (S.filter fun i => i ∉ D j).card = 2 := by
    have hsum := filter_card_add_filter_neg_card_eq_card (s := S) (p := fun i => i ∈ D j)
    omega
  obtain ⟨u1, u2, hu12, hUEq⟩ := card_eq_two.mp hUcard
  have hu1Mem : u1 ∈ S.filter (fun i => i ∉ D j) := by rw [hUEq]; simp
  have hu2Mem : u2 ∈ S.filter (fun i => i ∉ D j) := by rw [hUEq]; simp
  have hu1S : u1 ∈ S := (mem_filter.mp hu1Mem).1
  have hu1D : u1 ∉ D j := (mem_filter.mp hu1Mem).2
  have hu2S : u2 ∈ S := (mem_filter.mp hu2Mem).1
  have hu2D : u2 ∉ D j := (mem_filter.mp hu2Mem).2
  have hSmem : ∀ x ∈ S, x = m ∨ x = u1 ∨ x = u2 := by
    intro x hx
    by_cases hxD : x ∈ D j
    · left
      have hx' : x ∈ ({m} : Finset I) := by
        rw [← hmEq]
        exact mem_filter.mpr ⟨hx, hxD⟩
      exact mem_singleton.mp hx'
    · right
      have hx' : x ∈ ({u1, u2} : Finset I) := by
        rw [← hUEq]
        exact mem_filter.mpr ⟨hx, hxD⟩
      simpa using hx'
  obtain ⟨hzu1, c1, hc1⟩ := unmarked_sep_props htri (hd j) hz (mem_filter.mp hu1S).2 hu1D
  obtain ⟨hzu2, c2, hc2⟩ := unmarked_sep_props htri (hd j) hz (mem_filter.mp hu2S).2 hu2D
  have hc12 : c1 ≠ c2 := by
    intro hce
    subst hce
    have hnb := not_both_root_sides_sep hR htri h3 hcard c1
    rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
    · exact hu12 (h1.trans h2.symm)
    · exact hnb ⟨h1 ▸ (mem_filter.mp hu1S).2, h2 ▸ (mem_filter.mp hu2S).2⟩
    · exact hnb ⟨h2 ▸ (mem_filter.mp hu2S).2, h1 ▸ (mem_filter.mp hu1S).2⟩
    · exact hu12 (h1.trans h2.symm)
  constructor
  · have hsub : (univ.filter fun l : Fin (3 * k) => r ∈ D l) ⊆
        (univ.filter fun l : Fin (3 * k) => m ∈ D l) := by
      intro l hl
      have hrl : r ∈ D l := (mem_filter.mp hl).2
      have hnot_root (c : Bool) : (R (r, c)).1 ∉ D l ∧ (R (R (r, c))).1 ∉ D l := by
        rcases matching_cases (hd l) (r, c) with h | h | h
        · exact ⟨h.2.1, h.2.2⟩
        · exact False.elim (h.1 hrl)
        · exact False.elim (h.1 hrl)
      have hu1l : u1 ∉ D l := by
        rcases hc1 with h | h
        · rw [h]; exact (hnot_root c1).1
        · rw [h]; exact (hnot_root c1).2
      have hu2l : u2 ∉ D l := by
        rcases hc2 with h | h
        · rw [h]; exact (hnot_root c2).1
        · rw [h]; exact (hnot_root c2).2
      have hpos : 0 < (S.filter fun i => i ∈ D l).card := (hodd l).pos
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      obtain ⟨hxS, hxD⟩ := mem_filter.mp hx
      have hxm : x = m := by
        rcases hSmem x hxS with rfl | rfl | rfl
        · rfl
        · exact False.elim (hu1l hxD)
        · exact False.elim (hu2l hxD)
      exact mem_filter.mpr ⟨mem_univ _, hxm ▸ hxD⟩
    have heq : (univ.filter fun l : Fin (3 * k) => r ∈ D l) =
        (univ.filter fun l : Fin (3 * k) => m ∈ D l) := by
      apply eq_of_subset_of_card_le hsub
      rw [hfreq r, hfreq m]
    have hjm : j ∈ (univ.filter fun l : Fin (3 * k) => m ∈ D l) :=
      mem_filter.mpr ⟨mem_univ _, hmD⟩
    rw [← heq] at hjm
    exact (mem_filter.mp hjm).2
  · intro b
    have hex : ∃ u : I, u ∈ S ∧ z u = true ∧ (u = (R (r, b)).1 ∨ u = (R (R (r, b))).1) := by
      by_cases hb1 : b = c1
      · exact ⟨u1, hu1S, hzu1, hb1 ▸ hc1⟩
      · have hb2 : b = c2 := by
          cases b <;> cases c1 <;> cases c2 <;> simp_all
        exact ⟨u2, hu2S, hzu2, hb2 ▸ hc2⟩
    obtain ⟨u, huS, hzu, huSide⟩ := hex
    have hnb := not_both_root_sides_sep hR htri h3 hcard b
    have hzero_of_unsep (p : I × Bool) (hfp : f p = false)
        (hun : f (p.1, false) = f (p.1, true)) : z p.1 = false := by
      have hf0 : f (p.1, false) = false := by
        rcases p with ⟨v, pb⟩
        cases pb
        · exact hfp
        · exact hun.trans hfp
      exact (hunsep p.1 hun).trans hf0
    rcases huSide with hu1 | hu2
    · have h1S : f ((R (r, b)).1, false) ≠ f ((R (r, b)).1, true) :=
        hu1 ▸ (mem_filter.mp huS).2
      have h2un : f ((R (R (r, b))).1, false) = f ((R (R (r, b))).1, true) :=
        not_ne_iff.mp fun hne => hnb ⟨h1S, hne⟩
      have hz1 : z (R (r, b)).1 = true := hu1 ▸ hzu
      have hz2 : z (R (R (r, b))).1 = false :=
        hzero_of_unsep (R (R (r, b))) (away_root_false htri r z b).2.2 h2un
      rw [hz1, hz2]
      decide
    · have h2S : f ((R (R (r, b))).1, false) ≠ f ((R (R (r, b))).1, true) :=
        hu2 ▸ (mem_filter.mp huS).2
      have h1un : f ((R (r, b)).1, false) = f ((R (r, b)).1, true) :=
        not_ne_iff.mp fun hne => hnb ⟨hne, h2S⟩
      have hz1 : z (R (r, b)).1 = false :=
        hzero_of_unsep (R (r, b)) (away_root_false htri r z b).2.1 h1un
      have hz2 : z (R (R (r, b))).1 = true := hu2 ▸ hzu
      rw [hz1, hz2]
      decide

#print axioms three_root

end
end CutParityLaw.Triangles
