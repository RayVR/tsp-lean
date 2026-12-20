import PortCuts

/-!
# Port charges for a graph without two-edge cuts

Each port gets one unit. Ports at the two root vertices get zero units.
When a partition has two or more classes, each class has four or more outgoing ports.
The two root vertices remove a maximum of two of these ports from the total charge.
-/

namespace RailBridge.Ports

open Finset

variable {P J : Type} [DecidableEq P]
  {A : Finset P} {v t : P → P} {M : J → Finset P} {r x y : P}

private def unitCharge (v t : P → P) (r p : P) : ℕ :=
  if v p = v r ∨ v p = v (t r) then 0 else 1

private lemma class_varies {z : P → P} {c : P}
    (hc : c ∈ A.image fun p => z (v p))
    (hcard : 1 < (A.image fun p => z (v p)).card) :
    varies A v (fun u => decide (z u = c)) := by
  obtain ⟨p, hp, hzp⟩ := mem_image.mp hc
  obtain ⟨c', hc', hne⟩ := exists_mem_ne hcard c
  obtain ⟨q, hq, hzq⟩ := mem_image.mp hc'
  refine ⟨p, hp, q, hq, ?_⟩
  simp [hzp, hzq, hne]

private lemma class_out_eq_filter {z : P → P} (c : P) :
    out A v t (fun u => decide (z u = c)) =
      (A.filter fun p => z (v p) ≠ z (v (t p))).filter fun p => z (v p) = c := by
  ext p
  simp only [out, mem_filter, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hp, h1, h2⟩
    exact ⟨⟨hp, by intro h; exact h2 (h ▸ h1)⟩, h1⟩
  · rintro ⟨⟨hp, hne⟩, h1⟩
    exact ⟨hp, h1, fun h2 => hne (h1.trans h2.symm)⟩

private lemma class_out_ge_four (h : Frame A v t M)
    (hw : ∀ f : P → Bool, varies A v f → (out A v t f).card ≠ 2)
    {j : J} {z : P → P}
    (hz : ∀ p ∈ A, p ∉ M j → z (v p) = z (v (t p)))
    (hcard : 1 < (A.image fun p => z (v p)).card)
    {c : P} (hc : c ∈ A.image fun p => z (v p)) :
    4 ≤ ((A.filter fun p => z (v p) ≠ z (v (t p))).filter fun p => z (v p) = c).card := by
  let f : P → Bool := fun u => decide (z u = c)
  have hvar : varies A v f := class_varies hc hcard
  have hsub : out A v t f ⊆ M j := by
    intro p hp
    rw [class_out_eq_filter] at hp
    simp only [mem_filter] at hp
    by_contra hpM
    exact hp.1.2 (hz p hp.1.1 hpM)
  have h2 : 2 ≤ (out A v t f).card := h.wide f hvar
  have hne2 : (out A v t f).card ≠ 2 := hw f hvar
  have hne3 : (out A v t f).card ≠ 3 := h.triple j f hsub
  rw [← class_out_eq_filter]
  change 4 ≤ (out A v t f).card
  omega

private lemma cross_at_vertex_le_one (h : Frame A v t M) {j : J} {z : P → P}
    (hz : ∀ p ∈ A, p ∉ M j → z (v p) = z (v (t p))) (u : P) :
    ((A.filter fun p => z (v p) ≠ z (v (t p))).filter fun p => v p = u).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro p hp q hq
  simp only [mem_filter] at hp hq
  have hpM : p ∈ M j := by by_contra hnot; exact hp.1.2 (hz p hp.1.1 hnot)
  have hqM : q ∈ M j := by by_contra hnot; exact hq.1.2 (hz q hq.1.1 hnot)
  exact h.unique j p hp.1.1 q hq.1.1 hpM hqM (hp.2.trans hq.2.symm)

private lemma cross_root_le_two (h : Frame A v t M) {j : J} {z : P → P}
    (hz : ∀ p ∈ A, p ∉ M j → z (v p) = z (v (t p))) :
    ((A.filter fun p => z (v p) ≠ z (v (t p))).filter
      fun p => v p = v r ∨ v p = v (t r)).card ≤ 2 := by
  let X := A.filter fun p => z (v p) ≠ z (v (t p))
  have hsub : (X.filter fun p => v p = v r ∨ v p = v (t r)) ⊆
      (X.filter fun p => v p = v r) ∪ (X.filter fun p => v p = v (t r)) := by
    intro p hp
    obtain ⟨hpX, hvr | hvtr⟩ := mem_filter.mp hp
    · exact mem_union_left _ (mem_filter.mpr ⟨hpX, hvr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hpX, hvtr⟩)
  calc
    (X.filter fun p => v p = v r ∨ v p = v (t r)).card
        ≤ ((X.filter fun p => v p = v r) ∪ (X.filter fun p => v p = v (t r))).card :=
          card_le_card hsub
    _ ≤ (X.filter fun p => v p = v r).card + (X.filter fun p => v p = v (t r)).card :=
          card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (cross_at_vertex_le_one h hz (v r))
          (cross_at_vertex_le_one h hz (v (t r)))
    _ = 2 := rfl

private lemma cost_unitCharge (z : P → P) :
    cost A v t (unitCharge v t r) z =
      ((A.filter fun p => z (v p) ≠ z (v (t p))).filter
        fun p => ¬(v p = v r ∨ v p = v (t r))).card := by
  unfold cost unitCharge
  rw [← sum_filter_ne_zero]
  have hfilter : (A.filter fun p =>
      (if z (v p) = z (v (t p)) then 0 else if v p = v r ∨ v p = v (t r) then 0 else 1) ≠ 0) =
      (A.filter fun p => z (v p) ≠ z (v (t p))).filter
        fun p => ¬(v p = v r ∨ v p = v (t r)) := by
    ext p
    simp only [mem_filter]
    by_cases h1 : z (v p) = z (v (t p)) <;> by_cases h2 : v p = v r ∨ v p = v (t r) <;>
      simp [h1, h2]
  rw [hfilter]
  calc
    ∑ p ∈ (A.filter fun p => z (v p) ≠ z (v (t p))).filter
        (fun p => ¬(v p = v r ∨ v p = v (t r))),
        (if z (v p) = z (v (t p)) then 0 else if v p = v r ∨ v p = v (t r) then 0 else 1)
        = ∑ _p ∈ (A.filter fun p => z (v p) ≠ z (v (t p))).filter
            (fun p => ¬(v p = v r ∨ v p = v (t r))), 1 := by
          refine sum_congr rfl fun p hp => ?_
          simp only [mem_filter] at hp
          simp [hp.1.2, hp.2]
    _ = ((A.filter fun p => z (v p) ≠ z (v (t p))).filter
          fun p => ¬(v p = v r ∨ v p = v (t r))).card := by simp

theorem Frame.charge_wide (h : Frame A v t M) (hr : r ∈ A)
    (hd : ∀ u, (A.filter fun p => v p = u).card ≤ 3)
    (hw : ∀ f : P → Bool, varies A v f → (out A v t f).card ≠ 2) :
    ∃ a : P → ℕ, Charge A v t M r a := by
  have _ := hr
  refine ⟨unitCharge v t r, ?_, ?_, ?_, ?_⟩
  · intro p _
    dsimp only [unitCharge]
    split_ifs <;> omega
  · intro u
    calc
      ∑ p ∈ A.filter (fun p => v p = u), unitCharge v t r p
          ≤ ∑ _p ∈ A.filter (fun p => v p = u), 1 := by
            refine sum_le_sum fun p _ => ?_
            dsimp only [unitCharge]
            split_ifs <;> omega
      _ = (A.filter fun p => v p = u).card := by simp
      _ ≤ 3 := hd u
  · intro p _ hp
    simp [unitCharge, hp]
  · intro j z hz
    set C := A.image fun p => z (v p)
    by_cases hcard : C.card ≤ 1
    · have hzero : C.card - 1 = 0 := by omega
      simp [hzero]
    · push_neg at hcard
      set X := A.filter fun p => z (v p) ≠ z (v (t p))
      have hfib : X.card = ∑ c ∈ C, (X.filter fun p => z (v p) = c).card := by
        refine card_eq_sum_card_fiberwise fun p hp => ?_
        exact mem_image_of_mem _ (mem_filter.mp hp).1
      have hfour : 4 * C.card ≤ X.card := by
        calc
          4 * C.card = ∑ _c ∈ C, 4 := by simp [mul_comm]
          _ ≤ ∑ c ∈ C, (X.filter fun p => z (v p) = c).card :=
            sum_le_sum fun c hc => class_out_ge_four h hw hz hcard hc
          _ = X.card := hfib.symm
      have hsplit :
          (X.filter fun p => v p = v r ∨ v p = v (t r)).card +
            (X.filter fun p => ¬(v p = v r ∨ v p = v (t r))).card = X.card :=
        filter_card_add_filter_neg_card_eq_card _
      have hroot : (X.filter fun p => v p = v r ∨ v p = v (t r)).card ≤ 2 :=
        cross_root_le_two h hz
      have hcost : cost A v t (unitCharge v t r) z =
          (X.filter fun p => ¬(v p = v r ∨ v p = v (t r))).card :=
        cost_unitCharge z
      omega

#print axioms Frame.charge_wide

end RailBridge.Ports
