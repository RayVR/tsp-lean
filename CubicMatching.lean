import MatchedTours
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

private def edgeSubgraph
    (d : (↑G.edgeSet × Bool) ≃ G.Dart)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (D : Finset ↑G.edgeSet) : G.Subgraph where
  verts := Set.univ
  Adj v w := ∃ p, p.1 ∈ D ∧ (d p).fst = v ∧ (d p).snd = w
  adj_sub := by
    rintro v w ⟨p, hp, hv, hw⟩
    simp [← hv, ← hw]
  edge_vert := by simp
  symm := by
    rintro v w ⟨p, hp, hv, hw⟩
    refine ⟨(p.1, !p.2), hp, ?_, ?_⟩
    · rw [ht]
      exact hw
    · rw [ht]
      exact hv

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem mem_edgeSubgraph_edgeSet
    (d : (↑G.edgeSet × Bool) ≃ G.Dart)
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (D : Finset ↑G.edgeSet) (e : ↑G.edgeSet) :
    e.val ∈ (edgeSubgraph d ht D).edgeSet ↔ e ∈ D := by
  constructor
  · intro h
    rcases e with ⟨e, hee⟩
    induction e using Sym2.inductionOn with
    | _ v w =>
        obtain ⟨p, hp, hv, hw⟩ := h
        have hedge : (d p).edge = s(v, w) := by
          rw [SimpleGraph.Dart.edge]
          exact congrArg Sym2.mk (Prod.ext hv hw)
        have hep : p.1 = ⟨s(v, w), hee⟩ := by
          apply Subtype.ext
          rw [← he p, hedge]
        simpa [← hep] using hp
  · intro h
    let p : ↑G.edgeSet × Bool := (e, false)
    have hp : p.1 ∈ D := by simpa [p] using h
    have hpedge : (d p).edge ∈ (edgeSubgraph d ht D).edgeSet :=
      ⟨p, hp, rfl, rfl⟩
    simpa [he p] using hpedge

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem dart_eq_of_edge_eq_of_fst_eq {a b : G.Dart}
    (he : a.edge = b.edge) (hf : a.fst = b.fst) : a = b := by
  rcases (SimpleGraph.dart_edge_eq_iff a b).mp he with h | h
  · exact h
  · exfalso
    have hsnd : a.fst = b.snd := by
      calc
        a.fst = b.symm.fst := congrArg (fun x : G.Dart => x.fst) h
        _ = b.snd := rfl
    exact b.fst_ne_snd (hf.symm.trans hsnd)

omit [DecidableEq V] in
private theorem exists_port_fst
    (hg : G.IsRegularOfDegree 3)
    (d : (↑G.edgeSet × Bool) ≃ G.Dart) (v : V) :
    ∃ p, (d p).fst = v := by
  have hpos : 0 < G.degree v := by rw [hg.degree_eq]; omega
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
  let e : G.Dart := ⟨(v, w), hvw⟩
  exact ⟨d.symm e, by simp [e]⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem matching_selected_unique
    {R : Equiv.Perm (↑G.edgeSet × Bool)}
    (d : (↑G.edgeSet × Bool) ≃ G.Dart)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    {D : Finset ↑G.edgeSet} (hm : Matching R D)
    {p q : ↑G.edgeSet × Bool} (hp : p.1 ∈ D) (hq : q.1 ∈ D)
    (hfst : (d p).fst = (d q).fst) : p.1 = q.1 := by
  rcases (hsame p q).2 hfst with h | h | h
  · exact congrArg Prod.fst h
  · subst q
    have hmp := hm p
    simp only [Hits, hp, hq, if_true] at hmp
    omega
  · subst q
    have hmp := hm p
    simp only [Hits, hp, hq, if_true] at hmp
    omega

private theorem matching_iff_perfect
    (hg : G.IsRegularOfDegree 3)
    (d : (↑G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↑G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (D : Finset ↑G.edgeSet) :
    Matching R D ↔ (edgeSubgraph d ht D).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  constructor
  · intro hm v
    obtain ⟨p, hpv⟩ := exists_port_fst hg d v
    have hmp := hm p
    have hsel : p.1 ∈ D ∨ (R p).1 ∈ D ∨ (R (R p)).1 ∈ D := by
      by_contra h
      push_neg at h
      simp [Hits, h.1, h.2.1, h.2.2] at hmp
    obtain ⟨q, hq, hqv⟩ :
        ∃ q, q.1 ∈ D ∧ (d q).fst = v := by
      rcases hsel with hp | hp | hp
      · exact ⟨p, hp, hpv⟩
      · exact ⟨R p, hp, (hsame p (R p)).1 (Or.inr (Or.inl rfl)) |>.symm.trans hpv⟩
      · exact ⟨R (R p), hp,
          (hsame p (R (R p))).1 (Or.inr (Or.inr rfl)) |>.symm.trans hpv⟩
    refine ⟨(d q).snd, ⟨q, hq, hqv, rfl⟩, ?_⟩
    intro w hw
    obtain ⟨t, htD, htv, htw⟩ := hw
    have hrail : q.1 = t.1 :=
      matching_selected_unique d hsame hm hq htD (hqv.trans htv.symm)
    have hedge : (d q).edge = (d t).edge := by rw [he q, he t, hrail]
    have hdart : d q = d t :=
      dart_eq_of_edge_eq_of_fst_eq hedge (hqv.trans htv.symm)
    rw [← htw, ← hdart]
  · intro hperfect p
    obtain ⟨w, hw, hwu⟩ := hperfect (d p).fst
    obtain ⟨q, hq, hqfst, hqsnd⟩ := hw
    have hsamepq : Same R p q := (hsame p q).2 hqfst.symm
    have hex : p.1 ∈ D ∨ (R p).1 ∈ D ∨ (R (R p)).1 ∈ D := by
      rcases hsamepq with h | h | h <;> subst q
      · exact Or.inl hq
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr hq)
    have unique_rail {s t : ↑G.edgeSet × Bool}
        (hs : s.1 ∈ D) (htD : t.1 ∈ D)
        (hsv : (d s).fst = (d p).fst) (htv : (d t).fst = (d p).fst) :
        s.1 = t.1 := by
      have hsadj : (edgeSubgraph d ht D).Adj (d p).fst (d s).snd :=
        ⟨s, hs, hsv, rfl⟩
      have htadj : (edgeSubgraph d ht D).Adj (d p).fst (d t).snd :=
        ⟨t, htD, htv, rfl⟩
      have hsnd : (d s).snd = (d t).snd := (hwu _ hsadj).trans (hwu _ htadj).symm
      have hdart : d s = d t := SimpleGraph.Dart.ext _ _ (Prod.ext (hsv.trans htv.symm) hsnd)
      apply Subtype.ext
      rw [← he s, ← he t, hdart]
    have hpR : (d (R p)).fst = (d p).fst :=
      ((hsame p (R p)).1 (Or.inr (Or.inl rfl))).symm
    have hpRR : (d (R (R p))).fst = (d p).fst :=
      ((hsame p (R (R p))).1 (Or.inr (Or.inr rfl))).symm
    have hab : ¬ (p.1 ∈ D ∧ (R p).1 ∈ D) := by
      rintro ⟨hp, hp'⟩
      exact hR p (unique_rail hp hp' rfl hpR)
    have hac : ¬ (p.1 ∈ D ∧ (R (R p)).1 ∈ D) := by
      rintro ⟨hp, hp'⟩
      exact hR (R (R p)) (by
        rw [htri]
        exact (unique_rail hp hp' rfl hpRR).symm)
    have hbc : ¬ ((R p).1 ∈ D ∧ (R (R p)).1 ∈ D) := by
      rintro ⟨hp, hp'⟩
      exact hR (R p) (unique_rail hp hp' hpR hpRR)
    rcases hex with hp | hp | hp
    · have hb : (R p).1 ∉ D := fun h => hab ⟨hp, h⟩
      have hc : (R (R p)).1 ∉ D := fun h => hac ⟨hp, h⟩
      simp [Hits, hp, hb, hc]
    · have ha : p.1 ∉ D := fun h => hab ⟨h, hp⟩
      have hc : (R (R p)).1 ∉ D := fun h => hbc ⟨hp, h⟩
      simp [Hits, hp, ha, hc]
    · have ha : p.1 ∉ D := fun h => hac ⟨h, hp⟩
      have hb : (R p).1 ∉ D := fun h => hbc ⟨h, hp⟩
      simp [Hits, hp, ha, hb]

open Classical in
theorem cubic_matching
    (hg : G.IsRegularOfDegree 3)
    (d : (↑G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↑G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (k : ℕ) :
    Cover R k ↔ ∃ M : Fin (3 * k) → G.Subgraph,
      (∀ j, (M j).IsPerfectMatching) ∧
      ∀ e : ↑G.edgeSet,
        (univ.filter fun j => e.val ∈ (M j).edgeSet).card = k := by
  classical
  constructor
  · rintro ⟨D, hD, hcount⟩
    refine ⟨fun j => edgeSubgraph d ht (D j), ?_, ?_⟩
    · intro j
      exact (matching_iff_perfect hg d R he ht hR htri hsame (D j)).1 (hD j)
    · intro e
      simpa only [mem_edgeSubgraph_edgeSet d he ht] using hcount e
  · rintro ⟨M, hM, hcount⟩
    let D : Fin (3 * k) → Finset ↑G.edgeSet := fun j =>
      univ.filter fun e => e.val ∈ (M j).edgeSet
    refine ⟨D, ?_, ?_⟩
    · intro j
      apply (matching_iff_perfect hg d R he ht hR htri hsame (D j)).2
      have heq : edgeSubgraph d ht (D j) = M j := by
        apply SimpleGraph.Subgraph.ext
        · ext v
          simp only [edgeSubgraph, Set.mem_univ, iff_true]
          exact (iff_true_intro ((hM j).2 v)).symm
        · funext v w
          apply propext
          by_cases hvw : G.Adj v w
          · let e : ↑G.edgeSet := ⟨s(v, w), hvw⟩
            calc
              (edgeSubgraph d ht (D j)).Adj v w ↔
                  e.val ∈ (edgeSubgraph d ht (D j)).edgeSet :=
                SimpleGraph.Subgraph.mem_edgeSet.symm
              _ ↔ e ∈ D j := mem_edgeSubgraph_edgeSet d he ht (D j) e
              _ ↔ e.val ∈ (M j).edgeSet := by simp [D]
              _ ↔ (M j).Adj v w := SimpleGraph.Subgraph.mem_edgeSet
          · constructor
            · intro h
              exact (hvw ((edgeSubgraph d ht (D j)).adj_sub h)).elim
            · intro h
              exact (hvw ((M j).adj_sub h)).elim
      rw [heq]
      exact hM j
    · intro e
      simpa [D] using hcount e

#print axioms cubic_matching

end

end RailBridge.Subdivision
