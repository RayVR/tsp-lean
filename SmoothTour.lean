import SmoothShore
import ShoreTour
import CubicConnector

/-!
# Metric tours from smooth shores

A shore with equal parity on two pairs gives a metric tour with a `1 / 6` rebate on each new edge.
An open cubic graph with a clear root edge gives two cross pairings with this tour bound.
Regular child shores make both smooth graph points subtour feasible.
-/

namespace CutParityLaw

open Finset RailBridge TSPRealTours FractionalCuts

noncomputable section

section MetricTour

variable {V E U : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V}

/-- A surjective vertex map moves the tour bound of a smooth shore to an edge sum. -/
theorem Shore.smooth_tour_map [Fintype U] [DecidableEq U] [Nontrivial U]
    (hs : Shore g a) (σ : Equiv.Perm (Fin 4)) (k : Fin 3)
    (hp : ∀ p : Pattern, 0 < corner k p.1 p.2 →
      parity p (σ 0) = parity p (σ 1) ∧ parity p (σ 2) = parity p (σ 3))
    (b : V → U) (hb : Function.Surjective b) (r : U)
    (c : U → U → ℝ) (hsym : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0) (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (2 / 3) * ∑ e, c (b (smooth g a σ e).1) (b (smooth g a σ e).2) -
        (1 / 6) * (c (b (a (σ 0))) (b (a (σ 1))) + c (b (a (σ 2))) (b (a (σ 3)))) := by
  have hn (i j : U) : 0 ≤ c i j := by
    have h := htri i j i
    rw [hz, hsym j i] at h
    linarith
  obtain ⟨m, hc, he, hprice⟩ := hs.smooth_walk σ k hp
    (fun e => c (b (smooth g a σ e).1) (b (smooth g a σ e).2)) (fun _ => hn _ _)
  obtain ⟨l, hl, hcost⟩ := copies_tour (smooth g a σ) m hc he b hb r
  exact ⟨l, hl, (hcost c hsym hz htri).trans (by simpa [smooth] using hprice)⟩

/-- A shore with equal parity on each pair at `corner k` gives a metric tour on `smooth g a σ`. -/
theorem Shore.smooth_tour [Fintype V] [DecidableEq V] [Nontrivial V]
    (hs : Shore g a) (σ : Equiv.Perm (Fin 4)) (k : Fin 3)
    (hp : ∀ p : Pattern, 0 < corner k p.1 p.2 →
      parity p (σ 0) = parity p (σ 1) ∧ parity p (σ 2) = parity p (σ 3))
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0) (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3) * objective c (graphPoint 4 (smooth g a σ)) -
        (1 / 6) * (c (a (σ 0)) (a (σ 1)) + c (a (σ 2)) (a (σ 3))) := by
  obtain ⟨l, hl, hbound⟩ := hs.smooth_tour_map σ k hp id Function.surjective_id r c hsym hz htri
  refine ⟨l, hl, hbound.trans_eq ?_⟩
  rw [graphPoint_cost 4 (smooth g a σ) c hsym]
  simp only [id_eq]
  ring

end MetricTour

section Feasibility

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V}

private theorem crossing_not (g : E → V × V) (f : V → Bool) :
    crossing g (fun _ => 1) (fun v => !f v) = crossing g (fun _ => 1) f := by
  unfold crossing
  apply sum_congr rfl
  intro e _
  cases h1 : f (g e).1 <;> cases h2 : f (g e).2 <;> simp [h1, h2]

/-- A regular shore with loopless new edges and a cross-cut bound gives a subtour-feasible graph point. -/
theorem RegularShore.smooth_feasible [Fintype V] [DecidableEq V]
    (h : RegularShore g a) (σ : Equiv.Perm (Fin 4))
    (h01 : a (σ 0) ≠ a (σ 1)) (h23 : a (σ 2) ≠ a (σ 3))
    (hcross : ∀ f : V → Bool,
      f (a (σ 0)) = f (a (σ 1)) → f (a (σ 2)) = f (a (σ 3)) →
      f (a (σ 0)) ≠ f (a (σ 2)) → 4 ≤ crossing g (fun _ => 1) f) :
    SubtourFeasible (graphPoint 4 (smooth g a σ)) := by
  apply graphPoint_feasible 4 (by omega) (smooth g a σ)
  · rintro (e | b)
    · exact h.loopless e
    · cases b
      · exact h01
      · exact h23
  · intro f
    have hreg := h.close_properties.2.1 (fun v : Option V => v.elim 0 f)
    rw [Fintype.sum_sum_type, Fintype.sum_option] at hreg
    simp only [close, Option.elim_some, Option.elim_none, add_zero, zero_add] at hreg
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [smooth]
    have hperm : ∑ j : Fin 4, f (a j) =
        f (a (σ 0)) + f (a (σ 1)) + f (a (σ 2)) + f (a (σ 3)) := by
      rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
    omega
  · intro f hf
    obtain ⟨u, v, huv⟩ := hf
    have hpos : ∃ w, f w = true := by
      cases hu : f u <;> cases hv : f v
      · exact (huv (hu.trans hv.symm)).elim
      · exact ⟨v, hv⟩
      · exact ⟨u, hu⟩
      · exact (huv (hu.trans hv.symm)).elim
    have hneg : ∃ w, (!f w) = true := by
      cases hu : f u <;> cases hv : f v
      · exact (huv (hu.trans hv.symm)).elim
      · exact ⟨u, by simp [hu]⟩
      · exact ⟨v, by simp [hv]⟩
      · exact (huv (hu.trans hv.symm)).elim
    have hc1 := h.cut f hpos
    have hc2 := h.cut (fun w => !f w) hneg
    rw [outlet, ← Equiv.sum_comp σ, Fin.sum_univ_four] at hc1 hc2
    rw [crossing_not] at hc2
    have hbd : boundary (smooth g a σ) f =
        crossing g (fun _ => 1) f +
          jump (f (a (σ 0))) (f (a (σ 1))) +
          jump (f (a (σ 2))) (f (a (σ 3))) := by
      rw [boundary, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [smooth, crossing]
      have hjeq : (∑ e, jump (f (g e).1) (f (g e).2)) =
          ∑ e, if f (g e).1 ≠ f (g e).2 then 1 else 0 := by
        apply sum_congr rfl
        intro e _
        cases f (g e).1 <;> cases f (g e).2 <;> decide
      rw [hjeq]
      omega
    rw [hbd]
    cases hb0 : f (a (σ 0)) <;> cases hb1 : f (a (σ 1)) <;>
      cases hb2 : f (a (σ 2)) <;> cases hb3 : f (a (σ 3))
    all_goals simp only [hb0, hb1, hb2, hb3, Bool.not_false, Bool.not_true,
      Bool.toNat_false, Bool.toNat_true, jump, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] at hc1 hc2 ⊢
    any_goals omega
    · have h4 := hcross f (hb0.trans hb1.symm) (hb2.trans hb3.symm)
        (by rw [hb0, hb2]; decide)
      omega
    · have h4 := hcross f (hb0.trans hb1.symm) (hb2.trans hb3.symm)
        (by rw [hb0, hb2]; decide)
      omega

end Feasibility

namespace Triangles

open RailBridge.Subdivision

section CubicSmooth

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem nontrivial_sigma_child {I : Type} [Fintype I] [DecidableEq I]
    (hsize : 3 < Fintype.card I) (r : I) {W : Child r → Type}
    (a : ∀ i, Fin 4 → W i) : Nontrivial (Σ i : Child r, W i) := by
  have hcard : 2 ≤ Fintype.card (Child r) := by
    have hsub : Fintype.card (Child r) = Fintype.card I - 1 := by
      simp [Child]
    omega
  haveI : Nontrivial (Child r) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Child r)
  exact ⟨⟨⟨i, a i 0⟩, ⟨j, a j 0⟩, fun h => hij (congrArg Sigma.fst h)⟩⟩

private theorem pair02_13_eval :
    pair02_13 0 = 0 ∧ pair02_13 1 = 2 ∧ pair02_13 2 = 1 ∧ pair02_13 3 = 3 := by
  decide

private theorem pair03_12_eval :
    pair03_12 0 = 0 ∧ pair03_12 1 = 3 ∧ pair03_12 2 = 1 ∧ pair03_12 3 = 2 := by
  decide

/-- The two cross pairings of an open cubic graph with a clear root edge and child shores give metric tours. Each new edge gets a `1 / 6` rebate. -/
theorem cubic_smooth_tour
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hR3 : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (r : ↥G.edgeSet)
    (hclear : ClearRoot G r)
    (ρ : Child r → Equiv.Perm (Fin 4))
    {W E : Child r → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → W i} {g : ∀ i, E i → W i × W i}
    (hs : ∀ i, Shore (g i) (a i))
    (s : Σ i : Child r, W i)
    (c : (Σ i : Child r, W i) → (Σ i : Child r, W i) → ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    let u := locate a ∘ openPorts R r hR hR3 ρ
    (∃ l, IsTour s l ∧ pathCost c s l s ≤
      (4 / 3) * objective c (graphPoint 4 (smooth (join g a (openWire R r ρ)) u pair02_13)) -
        (1 / 6) * (c (u 0) (u 2) + c (u 1) (u 3))) ∧
    (∃ l, IsTour s l ∧ pathCost c s l s ≤
      (4 / 3) * objective c (graphPoint 4 (smooth (join g a (openWire R r ρ)) u pair03_12)) -
        (1 / 6) * (c (u 0) (u 3) + c (u 1) (u 2))) := by
  haveI : Nontrivial (Σ i : Child r, W i) := nontrivial_sigma_child (by have := five_le_edge_card_of_cut h3g r; omega) r a
  have hshore : Shore (join g a (openWire R r ρ)) (locate a ∘ openPorts R r hR hR3 ρ) :=
    (cubic_connector d R he ht hR hR3 hsame h3g r hclear ρ).1.substitute hs
  refine ⟨?_, ?_⟩
  · simpa only [pair02_13_eval.1, pair02_13_eval.2.1, pair02_13_eval.2.2.1, pair02_13_eval.2.2.2]
      using hshore.smooth_tour pair02_13 1 corner1_pair02_13 s c hsym hz htri
  · simpa only [pair03_12_eval.1, pair03_12_eval.2.1, pair03_12_eval.2.2.1, pair03_12_eval.2.2.2]
      using hshore.smooth_tour pair03_12 2 corner2_pair03_12 s c hsym hz htri

private theorem same_R_iff {I : Type} (R : Equiv.Perm (I × Bool))
    (hR3 : ∀ p, R (R (R p)) = p) (p q : I × Bool) :
    Same R (R p) q ↔ Same R p q := by
  constructor
  · intro h
    exact same_trans hR3 (Or.inr (Or.inl rfl)) h
  · intro h
    exact same_trans hR3 (same_symm hR3 (Or.inr (Or.inl rfl))) h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem clear_root_open_disjoint
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    {r : ↥G.edgeSet} (hclear : ClearRoot G r)
    {p q : ↥G.edgeSet × Bool}
    (hp : Same R p (r, false)) (hpr : p.1 ≠ r)
    (hq : Same R q (r, true)) (hqr : q.1 ≠ r) :
    p.1 ≠ q.1 ∧
      ∀ s : ↥G.edgeSet × Bool, ¬ ((s.1 = p.1 ∧ (R s).1 = q.1) ∨ (s.1 = q.1 ∧ (R s).1 = p.1)) := by
  let x := (d (r, false)).fst
  let y := (d (r, true)).fst
  have hy_snd : y = (d (r, false)).snd := by
    change (d (r, true)).fst = (d (r, false)).snd
    have htr : d (r, true) = (d (r, false)).symm := by simpa using ht (r, false)
    rw [htr]
    rfl
  have hr_val : r.val = s(x, y) := by
    rw [hy_snd, ← he (r, false)]
    rfl
  have hxy : x ≠ y := by
    rw [hy_snd]
    exact (d (r, false)).adj.ne
  have hpx : (d p).fst = x := (hsame p (r, false)).mp hp
  have hqy : (d q).fst = y := (hsame q (r, true)).mp hq
  let a := (d p).snd
  let b := (d q).snd
  have hp_val : p.1.val = s(x, a) := by
    rw [← hpx, ← he p]
    rfl
  have hq_val : q.1.val = s(y, b) := by
    rw [← hqy, ← he q]
    rfl
  have hxa : G.Adj x a := by
    rw [← hpx]
    exact (d p).adj
  have hyb : G.Adj y b := by
    rw [← hqy]
    exact (d q).adj
  have hay : a ≠ y := by
    intro h
    apply hpr
    apply Subtype.ext
    rw [hp_val, h, hr_val]
  have hbx : b ≠ x := by
    intro h
    apply hqr
    apply Subtype.ext
    rw [hq_val, h, Sym2.eq_swap, hr_val]
  have hab : a ≠ b := (hclear x y a b hr_val hxa hay hyb hbx).1
  constructor
  · intro hpq
    have hsym2 : s(x, a) = s(y, b) := by rw [← hp_val, ← hq_val, hpq]
    rcases Sym2.eq_iff.mp hsym2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy h1
    · exact hbx h1.symm
  · intro s hs
    have hsfst : (d s).fst = (d (R s)).fst :=
      (hsame s (R s)).mp (Or.inr (Or.inl rfl))
    have hvmem (t : ↥G.edgeSet × Bool) : (d t).fst ∈ t.1.val := by
      rw [← he t]
      change (d t).fst ∈ s((d t).fst, (d t).snd)
      exact Sym2.mem_mk_left _ _
    have h1 : (d s).fst ∈ p.1.val ∧ (d s).fst ∈ q.1.val := by
      rcases hs with ⟨hsp, hsq⟩ | ⟨hsq, hsp⟩
      · exact ⟨hsp ▸ hvmem s, hsfst ▸ hsq ▸ hvmem (R s)⟩
      · exact ⟨hsfst ▸ hsp ▸ hvmem (R s), hsq ▸ hvmem s⟩
    rw [hp_val, hq_val, Sym2.mem_iff, Sym2.mem_iff] at h1
    rcases h1 with ⟨h1 | h1, h2 | h2⟩
    · exact hxy (h1.symm.trans h2)
    · exact hbx (h2.symm.trans h1)
    · exact hay (h1.symm.trans h2)
    · exact hab (h1.symm.trans h2)

private theorem cubic_base_cross
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hR3 : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (r : ↥G.edgeSet)
    (ρ : Child r → Equiv.Perm (Fin 4))
    (f : Child r → Bool)
    (hf01 : f (openPorts R r hR hR3 ρ 0).1 ≠ f (openPorts R r hR hR3 ρ 1).1)
    (hf23 : f (openPorts R r hR hR3 ρ 2).1 ≠ f (openPorts R r hR hR3 ρ 3).1) :
    4 ≤ crossing (lower (openWire R r ρ)) (fun _ => 1) f := by
  have hne_f0 : (R (r, false)).1 ≠ r := (hR (r, false)).symm
  have hne_f1 : (R (R (r, false))).1 ≠ r := fun h =>
    hR (R (R (r, false))) (h.trans (congrArg Prod.fst (hR3 (r, false))).symm)
  have hne_t0 : (R (r, true)).1 ≠ r := (hR (r, true)).symm
  have hne_t1 : (R (R (r, true))).1 ≠ r := fun h =>
    hR (R (R (r, true))) (h.trans (congrArg Prod.fst (hR3 (r, true))).symm)
  have hcross_eq : crossing (lower (openWire R r ρ)) (fun _ => 1) f =
      (univ.filter fun q : Inner R r => f ⟨q.1.1, q.2.1⟩ ≠ f ⟨(R q.1).1, q.2.2⟩).card := by
    rw [card_filter]
    rfl
  rw [hcross_eq]
  let S := univ.filter fun q : Inner R r => f ⟨q.1.1, q.2.1⟩ ≠ f ⟨(R q.1).1, q.2.2⟩
  let qf : Inner R r := ⟨R (r, false), hne_f0, hne_f1⟩
  let qt : Inner R r := ⟨R (r, true), hne_t0, hne_t1⟩
  have hqf_mem : qf ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and, qf]
    exact hf01
  have hqt_mem : qt ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and, qt]
    exact hf23
  have hqf_ne_qt : qf ≠ qt := by
    intro h
    have hval := R.injective (congrArg Subtype.val h)
    simp at hval
  by_cases hex : ∃ p : ↥G.edgeSet × Bool, ¬ Same R p (r, false) ∧ ¬ Same R p (r, true) ∧
      ∃ (h1 : p.1 ≠ r) (h2 : (R p).1 ≠ r), f ⟨p.1, h1⟩ ≠ f ⟨(R p).1, h2⟩
  · obtain ⟨p, hnf, hnt, h1, h2, hfp⟩ := hex
    have h3 : (R (R p)).1 ≠ r := by
      intro hr
      cases hb : (R (R p)).2
      · exact hnf (Or.inr (Or.inr (Prod.ext hr hb)))
      · exact hnt (Or.inr (Or.inr (Prod.ext hr hb)))
    let a0 : Inner R r := ⟨p, h1, h2⟩
    let a1 : Inner R r := ⟨R p, h2, h3⟩
    let a2 : Inner R r := ⟨R (R p), h3, by rw [hR3]; exact h1⟩
    have ha0_mem : a0 ∈ S := by simpa [S, a0] using hfp
    have hdisj (q : Inner R r) (hq : Same R p q.1) : q ≠ qf ∧ q ≠ qt := by
      constructor
      · intro h
        apply hnf
        have hq' : q.1 = R (r, false) := congrArg Subtype.val h
        rw [hq'] at hq
        exact same_trans hR3 hq (same_symm hR3 (Or.inr (Or.inl rfl)))
      · intro h
        apply hnt
        have hq' : q.1 = R (r, true) := congrArg Subtype.val h
        rw [hq'] at hq
        exact same_trans hR3 hq (same_symm hR3 (Or.inr (Or.inl rfl)))
    have hd0 := hdisj a0 (Or.inl rfl)
    have hd1 := hdisj a1 (Or.inr (Or.inl rfl))
    have hd2 := hdisj a2 (Or.inr (Or.inr rfl))
    have ha01 : a0 ≠ a1 := fun h => hR p (congrArg (fun x : Inner R r => x.1.1) h)
    have ha02 : a0 ≠ a2 := fun h =>
      hR (R (R p)) ((congrArg (fun x : Inner R r => x.1.1) h).symm.trans
        (congrArg Prod.fst (hR3 p)).symm)
    by_cases h12 : f ⟨(R p).1, h2⟩ ≠ f ⟨(R (R p)).1, h3⟩
    · have ha1_mem : a1 ∈ S := by simpa [S, a1] using h12
      have hsub : ({qf, qt, a0, a1} : Finset (Inner R r)) ⊆ S := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard : ({qf, qt, a0, a1} : Finset (Inner R r)).card = 4 := by
        simp [hqf_ne_qt, hd0.1.symm, hd0.2.symm, hd1.1.symm, hd1.2.symm, ha01]
      exact hcard ▸ card_le_card hsub
    · push_neg at h12
      have ha2_mem : a2 ∈ S := by
        simp only [S, mem_filter, mem_univ, true_and, a2, hR3]
        rw [← h12]
        exact hfp.symm
      have hsub : ({qf, qt, a0, a2} : Finset (Inner R r)) ⊆ S := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard : ({qf, qt, a0, a2} : Finset (Inner R r)).card = 4 := by
        simp [hqf_ne_qt, hd0.1.symm, hd0.2.symm, hd2.1.symm, hd2.2.symm, ha02]
      exact hcard ▸ card_le_card hsub
  · exfalso
    push_neg at hex
    classical
    let g : ↥G.edgeSet × Bool → Bool := fun p =>
      if h : Same R p (r, false) ∨ Same R p (r, true) then false
      else f ⟨p.1, fun hr => h (by
        cases hb : p.2
        · exact Or.inl (Or.inl (Prod.ext hr hb))
        · exact Or.inr (Or.inl (Prod.ext hr hb)))⟩
    have hg_inv : ∀ p, g (R p) = g p := by
      intro p
      simp only [g, same_R_iff R hR3]
      split_ifs with h
      · rfl
      · push_neg at h
        exact (hex p h.1 h.2 _ _).symm
    have hex_true : ∃ p : ↥G.edgeSet × Bool, Same R p (r, false) ∧
        ∃ hp : p.1 ≠ r, f ⟨p.1, hp⟩ = true := by
      cases h0 : f ⟨(R (r, false)).1, hne_f0⟩
      · refine ⟨R (R (r, false)), same_symm hR3 (Or.inr (Or.inr rfl)), hne_f1, ?_⟩
        cases h1 : f ⟨(R (R (r, false))).1, hne_f1⟩
        · exact (hf01 (h0.trans h1.symm)).elim
        · rfl
      · exact ⟨R (r, false), same_symm hR3 (Or.inr (Or.inl rfl)), hne_f0, h0⟩
    obtain ⟨p₀, hp₀_same, hp₀_ne, hp₀_true⟩ := hex_true
    let q₀ : ↥G.edgeSet × Bool := (p₀.1, !p₀.2)
    have hq₀_fst : (d q₀).fst = (d p₀).snd := by
      have hts : d q₀ = (d p₀).symm := ht p₀
      rw [hts]
      rfl
    have hq₀_nf : ¬ Same R q₀ (r, false) := by
      intro hsf
      have h1 : (d p₀).fst = (d (r, false)).fst := (hsame p₀ (r, false)).mp hp₀_same
      have h2 : (d p₀).snd = (d (r, false)).fst := hq₀_fst ▸ (hsame q₀ (r, false)).mp hsf
      exact (d p₀).adj.ne (h1.trans h2.symm)
    have hq₀_nt : ¬ Same R q₀ (r, true) := by
      intro hst
      have h1 : (d p₀).fst = (d (r, false)).fst := (hsame p₀ (r, false)).mp hp₀_same
      have h2 : (d p₀).snd = (d (r, false)).snd := by
        have htr : d (r, true) = (d (r, false)).symm := by simpa using ht (r, false)
        calc
          (d p₀).snd = (d q₀).fst := hq₀_fst.symm
          _ = (d (r, true)).fst := (hsame q₀ (r, true)).mp hst
          _ = (d (r, false)).snd := by rw [htr]; rfl
      apply hp₀_ne
      apply Subtype.ext
      rw [← he p₀, ← he (r, false)]
      change s((d p₀).fst, (d p₀).snd) = s((d (r, false)).fst, (d (r, false)).snd)
      rw [h1, h2]
    have hnc : PathSubtour.Nonconstant g := by
      refine ⟨q₀, (r, false), ?_⟩
      have hgq : g q₀ = true := by
        simp only [g, hq₀_nf, hq₀_nt, or_self, ↓reduceDIte]
        exact hp₀_true
      have hgr : g (r, false) = false := by
        simp only [g, Same, true_or, ↓reduceDIte]
      rw [hgq, hgr]
      decide
    have h3 := cubic_block_cuts d R he ht hsame h3g g hg_inv hnc
    let ifalse := if f ⟨(R (r, false)).1, hne_f0⟩ = true then (R (r, false)).1
      else (R (R (r, false))).1
    let itrue := if f ⟨(R (r, true)).1, hne_t0⟩ = true then (R (r, true)).1
      else (R (R (r, true))).1
    have hsub : (univ.filter fun i : ↥G.edgeSet => g (i, false) ≠ g (i, true)) ⊆
        {ifalse, itrue} := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      have hir : i ≠ r := by
        intro h
        subst h
        have hgf : g (i, false) = false := by simp [g, Same]
        have hgt : g (i, true) = false := by simp [g, Same]
        exact hi (hgf.trans hgt.symm)
      have hbi : ∃ b : Bool, g (i, b) = true ∧ g (i, !b) = false := by
        cases hf : g (i, false) <;> cases ht' : g (i, true)
        · exact (hi (hf.trans ht'.symm)).elim
        · exact ⟨true, ht', hf⟩
        · exact ⟨false, hf, ht'⟩
        · exact (hi (hf.trans ht'.symm)).elim
      obtain ⟨b, hbt, hbf⟩ := hbi
      have hfi : f ⟨i, hir⟩ = true := by
        simp only [g] at hbt
        split_ifs at hbt
        exact hbt
      have hsame_i : Same R (i, !b) (r, false) ∨ Same R (i, !b) (r, true) := by
        by_cases h : Same R (i, !b) (r, false) ∨ Same R (i, !b) (r, true)
        · exact h
        · exfalso
          have hgb : g (i, !b) = f ⟨i, hir⟩ := by simp only [g, h, ↓reduceDIte]
          rw [hgb, hfi] at hbf
          exact Bool.noConfusion hbf
      simp only [mem_insert, mem_singleton]
      rcases hsame_i with hsf | hst
      · left
        have hs' := same_symm hR3 hsf
        rcases hs' with h | h | h
        · exact (hir (congrArg Prod.fst h).symm).elim
        · have heq : i = (R (r, false)).1 := (congrArg Prod.fst h).symm
          have hft : f ⟨(R (r, false)).1, hne_f0⟩ = true := by
            have : (⟨(R (r, false)).1, hne_f0⟩ : Child r) = ⟨i, hir⟩ := Subtype.ext heq.symm
            rw [this, hfi]
          simp [ifalse, hft, heq]
        · have heq : i = (R (R (r, false))).1 := (congrArg Prod.fst h).symm
          have hft : f ⟨(R (R (r, false))).1, hne_f1⟩ = true := by
            have : (⟨(R (R (r, false))).1, hne_f1⟩ : Child r) = ⟨i, hir⟩ := Subtype.ext heq.symm
            rw [this, hfi]
          have hff : f ⟨(R (r, false)).1, hne_f0⟩ = false := by
            cases hc : f ⟨(R (r, false)).1, hne_f0⟩
            · rfl
            · exact (hf01 (hc.trans hft.symm)).elim
          simp [ifalse, hff, heq]
      · right
        have hs' := same_symm hR3 hst
        rcases hs' with h | h | h
        · exact (hir (congrArg Prod.fst h).symm).elim
        · have heq : i = (R (r, true)).1 := (congrArg Prod.fst h).symm
          have hft : f ⟨(R (r, true)).1, hne_t0⟩ = true := by
            have : (⟨(R (r, true)).1, hne_t0⟩ : Child r) = ⟨i, hir⟩ := Subtype.ext heq.symm
            rw [this, hfi]
          simp [itrue, hft, heq]
        · have heq : i = (R (R (r, true))).1 := (congrArg Prod.fst h).symm
          have hft : f ⟨(R (R (r, true))).1, hne_t1⟩ = true := by
            have : (⟨(R (R (r, true))).1, hne_t1⟩ : Child r) = ⟨i, hir⟩ := Subtype.ext heq.symm
            rw [this, hfi]
          have hff : f ⟨(R (r, true)).1, hne_t0⟩ = false := by
            cases hc : f ⟨(R (r, true)).1, hne_t0⟩
            · rfl
            · exact (hf23 (hc.trans hft.symm)).elim
          simp [itrue, hff, heq]
    have hle2 : (univ.filter fun i : ↥G.edgeSet => g (i, false) ≠ g (i, true)).card ≤ 2 :=
      (card_le_card hsub).trans (card_le_two)
    omega

private theorem substitute_smooth_cross_true
    {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {W E : I → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → W i} {g : ∀ i, E i → W i × W i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hu : Function.Bijective (pinList u e))
    (hr : ∀ i, RegularShore (g i) (a i))
    (σ : Equiv.Perm (Fin 4))
    (h23 : (u (σ 2)).1 ≠ (u (σ 3)).1)
    (hno23 : ∀ b, ¬ (((e b).1.1 = (u (σ 2)).1 ∧ (e b).2.1 = (u (σ 3)).1) ∨
      ((e b).1.1 = (u (σ 3)).1 ∧ (e b).2.1 = (u (σ 2)).1)))
    (hcross : ∀ y : I → Bool,
      y (u (σ 0)).1 = y (u (σ 1)).1 → y (u (σ 2)).1 = y (u (σ 3)).1 →
      y (u (σ 0)).1 ≠ y (u (σ 2)).1 → 4 ≤ crossing (lower e) (fun _ => 1) y)
    (z : (Σ i, W i) → Bool)
    (hz0 : z (locate a (u (σ 0))) = true) (hz1 : z (locate a (u (σ 1))) = true)
    (hz2 : z (locate a (u (σ 2))) = false) (hz3 : z (locate a (u (σ 3))) = false) :
    4 ≤ crossing (join g a e) (fun _ => 1) z := by
  classical
  have hjoin_cross : crossing (join g a e) (fun _ => 1) z =
      (∑ i, crossing (g i) (fun _ => 1) (fun v => z ⟨i, v⟩)) +
        crossing e (fun _ => 1) (z ∘ locate a) := by
    simp only [crossing, Fintype.sum_sum_type, Fintype.sum_sigma, join, Function.comp_apply]
  let y : I → Bool := fun i => decide (∃ v, z ⟨i, v⟩ = true)
  have hy0 : y (u (σ 0)).1 = true := decide_eq_true ⟨a (u (σ 0)).1 (u (σ 0)).2, hz0⟩
  have hy1 : y (u (σ 1)).1 = true := decide_eq_true ⟨a (u (σ 1)).1 (u (σ 1)).2, hz1⟩
  have hraise : crossing (lower e) (fun _ => 1) y +
      ∑ j : Fin 4, (y (u j).1 ^^ z (locate a (u j))).toNat ≤
      crossing (join g a e) (fun _ => 1) z := by
    let d : I × Fin 4 → ℕ := fun p => (y p.1 ^^ z (locate a p)).toNat
    have hstep (b : B) :
        (if y (e b).1.1 ≠ y (e b).2.1 then 1 else 0) ≤
          d (e b).2 + d (e b).1 +
            (if z (locate a (e b).1) ≠ z (locate a (e b).2) then 1 else 0) := by
      simp only [d]
      cases y (e b).1.1 <;> cases y (e b).2.1 <;>
        cases z (locate a (e b).1) <;> cases z (locate a (e b).2) <;> decide
    have hb : crossing (lower e) (fun _ => 1) y ≤
        (∑ b, (d (e b).2 + d (e b).1)) + crossing e (fun _ => 1) (z ∘ locate a) := by
      unfold crossing
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro b _
      simpa [lower, Function.comp_apply] using hstep b
    have hchild : (∑ i, ∑ j : Fin 4, d (i, j)) ≤
        ∑ i, crossing (g i) (fun _ => 1) (fun v => z ⟨i, v⟩) := by
      apply sum_le_sum
      intro i _
      exact child_pays (hr i) (fun v => z ⟨i, v⟩) (y i) (by simp [y])
    have hpt := pin_total hu d
    rw [hjoin_cross]
    change crossing (lower e) (fun _ => 1) y + ∑ j, d (u j) ≤ _
    omega
  have hdef_sum : (∑ j : Fin 4, (y (u j).1 ^^ z (locate a (u j))).toNat) =
      (y (u (σ 2)).1).toNat + (y (u (σ 3)).1).toNat := by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
    simp [hz0, hz1, hz2, hz3, hy0, hy1]
  rw [hdef_sum] at hraise
  cases hy2 : y (u (σ 2)).1 <;> cases hy3 : y (u (σ 3)).1
  · have hc := hcross y (hy0.trans hy1.symm) (hy2.trans hy3.symm) (by rw [hy0, hy2]; decide)
    omega
  · have hc := hreg.cut (fun i => !y i) ⟨(u (σ 2)).1, by simp [hy2]⟩
    rw [outlet, crossing_not] at hc
    have hports : (∑ j : Fin 4, (!y (u j).1).toNat) = 1 := by
      rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
      simp [hy0, hy1, hy2, hy3]
    simp only [Function.comp_apply] at hc
    rw [hports] at hc
    simp only [hy2, hy3, Bool.toNat_false, Bool.toNat_true] at hraise
    omega
  · have hc := hreg.cut (fun i => !y i) ⟨(u (σ 3)).1, by simp [hy3]⟩
    rw [outlet, crossing_not] at hc
    have hports : (∑ j : Fin 4, (!y (u j).1).toNat) = 1 := by
      rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
      simp [hy0, hy1, hy2, hy3]
    simp only [Function.comp_apply] at hc
    rw [hports] at hc
    simp only [hy2, hy3, Bool.toNat_false, Bool.toNat_true] at hraise
    omega
  · by_cases hall : ∀ i, y i = true
    · let i₂ := (u (σ 2)).1
      let i₃ := (u (σ 3)).1
      let d : I × Fin 4 → ℕ := fun p => (!z (locate a p)).toNat
      let din : I × Fin 4 → ℕ := fun p => if p.1 = i₂ ∨ p.1 = i₃ then d p else 0
      let dout : I × Fin 4 → ℕ := fun p => if p.1 = i₂ ∨ p.1 = i₃ then 0 else d p
      have hstep (b : B) :
          din (e b).2 + din (e b).1 ≤
            (if z (locate a (e b).1) ≠ z (locate a (e b).2) then 1 else 0) +
              (dout (e b).2 + dout (e b).1) := by
        have hloop : (e b).1.1 ≠ (e b).2.1 := hreg.loopless b
        have hno := hno23 b
        have hbit (x w : Bool) : (!x).toNat ≤ (if x ≠ w then 1 else 0) + (!w).toNat := by
          cases x <;> cases w <;> decide
        by_cases h1 : (e b).1.1 = i₂ ∨ (e b).1.1 = i₃ <;>
          by_cases h2 : (e b).2.1 = i₂ ∨ (e b).2.1 = i₃
        · exfalso
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact hloop (h1.trans h2.symm)
          · exact hno (Or.inl ⟨h1, h2⟩)
          · exact hno (Or.inr ⟨h1, h2⟩)
          · exact hloop (h1.trans h2.symm)
        · have hb1 := hbit (z (locate a (e b).1)) (z (locate a (e b).2))
          simp only [din, dout, d, h1, h2, ↓reduceIte]
          omega
        · have hb2 := hbit (z (locate a (e b).2)) (z (locate a (e b).1))
          have hsym_ne : (if z (locate a (e b).2) ≠ z (locate a (e b).1) then 1 else 0) =
              if z (locate a (e b).1) ≠ z (locate a (e b).2) then 1 else 0 := by
            cases z (locate a (e b).1) <;> cases z (locate a (e b).2) <;> decide
          simp only [din, dout, d, h1, h2, ↓reduceIte]
          omega
        · simp only [din, dout, h1, h2, ↓reduceIte]
          omega
      have hbd : (∑ b, (din (e b).2 + din (e b).1)) ≤
          crossing e (fun _ => 1) (z ∘ locate a) + ∑ b, (dout (e b).2 + dout (e b).1) := by
        unfold crossing
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro b _
        simpa [Function.comp_apply] using hstep b
      have hu_in : (∑ j : Fin 4, din (u j)) ≤ 2 := by
        calc
          (∑ j : Fin 4, din (u j)) ≤ ∑ j : Fin 4, d (u j) := by
            apply sum_le_sum
            intro j _
            simp only [din]
            split_ifs <;> omega
          _ = 2 := by
            rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
            simp [d, hz0, hz1, hz2, hz3]
      have hpin_in := pin_total hu din
      have hpin_out := pin_total hu dout
      have hsum_in : (∑ i, ∑ k : Fin 4, din (i, k)) =
          (∑ k : Fin 4, d (i₂, k)) + ∑ k : Fin 4, d (i₃, k) := by
        have hrewrite : (∑ i, ∑ k : Fin 4, din (i, k)) =
            ∑ i, if i = i₂ ∨ i = i₃ then ∑ k : Fin 4, d (i, k) else 0 := by
          apply sum_congr rfl
          intro i _
          simp only [din]
          split_ifs <;> simp
        rw [hrewrite, ← sum_filter]
        have hflt : (univ.filter fun i : I => i = i₂ ∨ i = i₃) = {i₂, i₃} := by
          ext i
          simp
        rw [hflt, sum_pair h23]
      have hc2 := (hr i₂).cut (fun v => !z ⟨i₂, v⟩)
        ⟨a i₂ (u (σ 2)).2, by simpa [i₂, locate] using hz2⟩
      have hc3 := (hr i₃).cut (fun v => !z ⟨i₃, v⟩)
        ⟨a i₃ (u (σ 3)).2, by simpa [i₃, locate] using hz3⟩
      rw [outlet, crossing_not] at hc2 hc3
      have hsum_out : (∑ i, ∑ k : Fin 4, dout (i, k)) ≤
          ∑ i, if i = i₂ ∨ i = i₃ then 0 else crossing (g i) (fun _ => 1) (fun v => z ⟨i, v⟩) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i = i₂ ∨ i = i₃
        · simp [dout, hi]
        · simp only [dout, hi, ↓reduceIte]
          have hp := child_pays (hr i) (fun v => z ⟨i, v⟩) true (by
            simpa [y] using hall i)
          simpa [d, locate] using hp
      have hsplit : (∑ i, if i = i₂ ∨ i = i₃ then 0
            else crossing (g i) (fun _ => 1) (fun v => z ⟨i, v⟩)) +
          crossing (g i₂) (fun _ => 1) (fun v => z ⟨i₂, v⟩) +
          crossing (g i₃) (fun _ => 1) (fun v => z ⟨i₃, v⟩) =
          ∑ i, crossing (g i) (fun _ => 1) (fun v => z ⟨i, v⟩) := by
        have hpair : (∑ i, if i = i₂ ∨ i = i₃ then
              crossing (g i) (fun _ => 1) (fun v => z ⟨i, v⟩) else 0) =
            crossing (g i₂) (fun _ => 1) (fun v => z ⟨i₂, v⟩) +
              crossing (g i₃) (fun _ => 1) (fun v => z ⟨i₃, v⟩) := by
          rw [← sum_filter]
          have hflt : (univ.filter fun i : I => i = i₂ ∨ i = i₃) = {i₂, i₃} := by
            ext i
            simp
          rw [hflt, sum_pair h23]
        rw [add_assoc, ← hpair]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        split_ifs <;> omega
      have hports2 : (∑ k : Fin 4, (!z ⟨i₂, a i₂ k⟩).toNat) = ∑ k : Fin 4, d (i₂, k) := rfl
      have hports3 : (∑ k : Fin 4, (!z ⟨i₃, a i₃ k⟩).toNat) = ∑ k : Fin 4, d (i₃, k) := rfl
      rw [hports2] at hc2
      rw [hports3] at hc3
      rw [hjoin_cross]
      omega
    · push_neg at hall
      obtain ⟨i, hi⟩ := hall
      have hif : y i = false := Bool.eq_false_of_not_eq_true hi
      have hc := hreg.cut (fun j => !y j) ⟨i, by simp [hif]⟩
      rw [outlet, crossing_not] at hc
      have hports : (∑ j : Fin 4, (!y (u j).1).toNat) = 0 := by
        rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
        simp [hy0, hy1, hy2, hy3]
      simp only [Function.comp_apply] at hc
      rw [hports] at hc
      omega

private theorem substitute_smooth_cross
    {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {W E : I → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → W i} {g : ∀ i, E i → W i × W i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hu : Function.Bijective (pinList u e))
    (hr : ∀ i, RegularShore (g i) (a i))
    (σ : Equiv.Perm (Fin 4))
    (h23 : (u (σ 2)).1 ≠ (u (σ 3)).1)
    (hno23 : ∀ b, ¬ (((e b).1.1 = (u (σ 2)).1 ∧ (e b).2.1 = (u (σ 3)).1) ∨
      ((e b).1.1 = (u (σ 3)).1 ∧ (e b).2.1 = (u (σ 2)).1)))
    (hcross : ∀ y : I → Bool,
      y (u (σ 0)).1 = y (u (σ 1)).1 → y (u (σ 2)).1 = y (u (σ 3)).1 →
      y (u (σ 0)).1 ≠ y (u (σ 2)).1 → 4 ≤ crossing (lower e) (fun _ => 1) y)
    (z : (Σ i, W i) → Bool)
    (h01 : z (locate a (u (σ 0))) = z (locate a (u (σ 1))))
    (h23z : z (locate a (u (σ 2))) = z (locate a (u (σ 3))))
    (h02 : z (locate a (u (σ 0))) ≠ z (locate a (u (σ 2)))) :
    4 ≤ crossing (join g a e) (fun _ => 1) z := by
  cases hz0 : z (locate a (u (σ 0)))
  · have hz1 : z (locate a (u (σ 1))) = false := h01.symm.trans hz0
    have hz2 : z (locate a (u (σ 2))) = true := by
      cases hc : z (locate a (u (σ 2)))
      · exact (h02 (hz0.trans hc.symm)).elim
      · rfl
    have hz3 : z (locate a (u (σ 3))) = true := h23z.symm.trans hz2
    rw [← crossing_not]
    exact substitute_smooth_cross_true hreg hu hr σ h23 hno23 hcross (fun x => !z x)
      (by simp [hz0]) (by simp [hz1]) (by simp [hz2]) (by simp [hz3])
  · have hz1 : z (locate a (u (σ 1))) = true := h01.symm.trans hz0
    have hz2 : z (locate a (u (σ 2))) = false := by
      cases hc : z (locate a (u (σ 2)))
      · rfl
      · exact (h02 (hz0.trans hc.symm)).elim
    have hz3 : z (locate a (u (σ 3))) = false := h23z.symm.trans hz2
    exact substitute_smooth_cross_true hreg hu hr σ h23 hno23 hcross z hz0 hz1 hz2 hz3

/-- Regular child shores make both cross-paired smooth graphs of an open cubic graph subtour feasible. -/
theorem cubic_smooth_feasible
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hR3 : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (r : ↥G.edgeSet)
    (hclear : ClearRoot G r)
    (ρ : Child r → Equiv.Perm (Fin 4))
    {W E : Child r → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → W i} {g : ∀ i, E i → W i × W i}
    (hr : ∀ i, RegularShore (g i) (a i)) :
    let u := locate a ∘ openPorts R r hR hR3 ρ
    SubtourFeasible (graphPoint 4 (smooth (join g a (openWire R r ρ)) u pair02_13)) ∧
    SubtourFeasible (graphPoint 4 (smooth (join g a (openWire R r ρ)) u pair03_12)) := by
  have h3 := cubic_block_cuts d R he ht hsame h3g
  have hreg_base : RegularShore (lower (openWire R r ρ)) (Prod.fst ∘ openPorts R r hR hR3 ρ) :=
    (open_regular R r hR hR3 h3 ρ).1
  have hbij := open_bijective R r hR hR3 ρ
  have hreg_sub : RegularShore (join g a (openWire R r ρ))
      (locate a ∘ openPorts R r hR hR3 ρ) :=
    hreg_base.substitute hbij hr
  have h02 := clear_root_open_disjoint d R he ht hsame hclear
    (same_symm hR3 (Or.inr (Or.inl rfl))) (hR (r, false)).symm
    (same_symm hR3 (Or.inr (Or.inl rfl))) (hR (r, true)).symm
  have h13 := clear_root_open_disjoint d R he ht hsame hclear
    (same_symm hR3 (Or.inr (Or.inr rfl)))
    (fun h => hR (R (R (r, false))) (h.trans (congrArg Prod.fst (hR3 (r, false))).symm))
    (same_symm hR3 (Or.inr (Or.inr rfl)))
    (fun h => hR (R (R (r, true))) (h.trans (congrArg Prod.fst (hR3 (r, true))).symm))
  have h03 := clear_root_open_disjoint d R he ht hsame hclear
    (same_symm hR3 (Or.inr (Or.inl rfl))) (hR (r, false)).symm
    (same_symm hR3 (Or.inr (Or.inr rfl)))
    (fun h => hR (R (R (r, true))) (h.trans (congrArg Prod.fst (hR3 (r, true))).symm))
  have h12 := clear_root_open_disjoint d R he ht hsame hclear
    (same_symm hR3 (Or.inr (Or.inr rfl)))
    (fun h => hR (R (R (r, false))) (h.trans (congrArg Prod.fst (hR3 (r, false))).symm))
    (same_symm hR3 (Or.inr (Or.inl rfl))) (hR (r, true)).symm
  constructor
  · apply hreg_sub.smooth_feasible pair02_13
    · simp only [Function.comp_apply, pair02_13_eval.1, pair02_13_eval.2.1]
      intro h
      exact h02.1 (congrArg (fun x : Σ i : Child r, W i => x.1.1) h)
    · simp only [Function.comp_apply, pair02_13_eval.2.2.1, pair02_13_eval.2.2.2]
      intro h
      exact h13.1 (congrArg (fun x : Σ i : Child r, W i => x.1.1) h)
    · intro z hz01 hz23 hz02
      apply substitute_smooth_cross hreg_base hbij hr pair02_13
      · simp only [pair02_13_eval.2.2.1, pair02_13_eval.2.2.2]
        intro h
        exact h13.1 (congrArg Subtype.val h)
      · intro b hb
        simp only [pair02_13_eval.2.2.1, pair02_13_eval.2.2.2, openWire] at hb
        apply h13.2 b.1
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · intro y hy01 hy23 hy02
        simp only [pair02_13_eval.1, pair02_13_eval.2.1, pair02_13_eval.2.2.1,
          pair02_13_eval.2.2.2] at hy01 hy23 hy02
        exact cubic_base_cross d R he ht hR hR3 hsame h3g r ρ y hy02
          (by rw [← hy01, ← hy23]; exact hy02)
      · exact hz01
      · exact hz23
      · exact hz02
  · apply hreg_sub.smooth_feasible pair03_12
    · simp only [Function.comp_apply, pair03_12_eval.1, pair03_12_eval.2.1]
      intro h
      exact h03.1 (congrArg (fun x : Σ i : Child r, W i => x.1.1) h)
    · simp only [Function.comp_apply, pair03_12_eval.2.2.1, pair03_12_eval.2.2.2]
      intro h
      exact h12.1 (congrArg (fun x : Σ i : Child r, W i => x.1.1) h)
    · intro z hz01 hz23 hz02
      apply substitute_smooth_cross hreg_base hbij hr pair03_12
      · simp only [pair03_12_eval.2.2.1, pair03_12_eval.2.2.2]
        intro h
        exact h12.1 (congrArg Subtype.val h)
      · intro b hb
        simp only [pair03_12_eval.2.2.1, pair03_12_eval.2.2.2, openWire] at hb
        apply h12.2 b.1
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · intro y hy01 hy23 hy02
        simp only [pair03_12_eval.1, pair03_12_eval.2.1, pair03_12_eval.2.2.1,
          pair03_12_eval.2.2.2] at hy01 hy23 hy02
        exact cubic_base_cross d R he ht hR hR3 hsame h3g r ρ y hy02
          (by rw [← hy23, ← hy01]; exact hy02.symm)
      · exact hz01
      · exact hz23
      · exact hz02

end CubicSmooth

end Triangles

#print axioms Shore.smooth_tour_map
#print axioms Shore.smooth_tour
#print axioms RegularShore.smooth_feasible
#print axioms Triangles.cubic_smooth_tour
#print axioms Triangles.cubic_smooth_feasible

end
end CutParityLaw
