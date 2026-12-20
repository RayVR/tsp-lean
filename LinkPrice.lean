import LinkColors

/-!
# Connect a flexible shore and a four-port shore

Two edges connect the inner ports of the two shores.
The flat response repairs one of these edges at minimum cost.
The other two modes use no repair on these edges.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F}

private lemma assemble {X Y : Type} [Fintype Y] [DecidableEq Y]
    {q : Y → X × X} {c : Port → X} {w : Y → ℝ} {i : Fin 3} (hi : i ≠ 0)
    {U0 H0 U1 H1 U2 H2 : Finset Y}
    (h0 : Response q (ends c 0) false U0 H0)
    (h1 : Response q (ends c (across i 1)) false U1 H1)
    (h2 : Response q (ends c (across i 2)) false U2 H2) :
    ∃ S H : Fin 3 → Finset Y, (∀ k, Response q (ends c k) false (S k) (H k)) ∧
      (∑ k, ∑ e ∈ H k, w e) = (∑ e ∈ H0, w e) + (∑ e ∈ H1, w e) + (∑ e ∈ H2, w e) := by
  fin_cases i
  · exact absurd rfl hi
  · refine ⟨![U0, U1, U2], ![H0, H1, H2], fun k => by fin_cases k <;> assumption, ?_⟩
    simp [Fin.sum_univ_three, add_assoc]
  · refine ⟨![U0, U2, U1], ![H0, H2, H1], fun k => by fin_cases k <;> assumption, ?_⟩
    simp [Fin.sum_univ_three]
    ring

theorem link_four_port (hl : Flexible g a B) (hr : FourPort h b C) :
    FourPort (link g a h b) (rim a b) (B.disjSum (C.disjSum univ)) := by
  refine ⟨link_total hl.total hr.total, fun w hw => ?_⟩
  obtain ⟨i, Sl, Hl, Tl, Jl, hi, hodd, hall, hpl⟩ :=
    hl.price (fun e => w (.inl e)) (fun e => hw (.inl e)) 0
  obtain ⟨Sr, Hr, hrr, hpr⟩ :=
    hr.price (fun e => w (.inr (.inl e))) (fun e => hw (.inr (.inl e)))
  let m : Bool := if w (.inr (.inr false)) ≤ w (.inr (.inr true)) then false else true
  have hm : 2 * w (.inr (.inr m)) ≤ ∑ t : Bool, w (.inr (.inr t)) := by
    rw [Fintype.sum_bool]
    dsimp [m]
    split_ifs with h <;> linarith only [h]
  obtain ⟨U0, hU0⟩ := link_flat hl.total hr.total hall (hrr 0) m
  obtain ⟨U1, hU1⟩ := link_across hi (by decide) hr.total hodd (hrr 1)
  obtain ⟨U2, hU2⟩ := link_across hi (by decide) hr.total hodd (hrr 2)
  obtain ⟨S, H, hS, hH⟩ := assemble (w := w) hi hU0 hU1 hU2
  refine ⟨S, H, hS, ?_⟩
  rw [hH, link_sum, link_sum, link_sum, link_sum]
  simp only [sum_singleton, sum_empty, add_zero]
  rw [Fin.sum_univ_three] at hpr
  linarith only [hpl, hpr, hm]

#print axioms link_four_port

end RailBridge.TwoPort

/-!
# Make a flexible response from two four-port shores

Two edges connect two four-port shores.
An all-blue response uses mode zero on each shore and one of the new edges.
A split response uses one pair of nonzero modes and no repair on the new edges.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F}

private lemma choose_across (cL cR : Fin 3 → ℝ) (k : Fin 3) :
    ∃ i j : Fin 3, i ≠ 0 ∧ j ≠ 0 ∧ across i j ≠ k ∧
      2 * (cL i + cR j) ≤ cL 1 + cL 2 + cR 1 + cR 2 := by
  by_cases hk : k = 1
  · subst hk
    by_cases h : cL 1 + cR 2 ≤ cL 2 + cR 1
    · exact ⟨1, 2, by decide, by decide, by decide, by linarith only [h]⟩
    · exact ⟨2, 1, by decide, by decide, by decide, by linarith only [h]⟩
  · by_cases h : cL 1 + cR 1 ≤ cL 2 + cR 2
    · exact ⟨1, 1, by decide, by decide, by simpa [across] using Ne.symm hk, by linarith only [h]⟩
    · exact ⟨2, 2, by decide, by decide, by simpa [across] using Ne.symm hk, by linarith only [h]⟩

theorem link_flexible (hl : FourPort g a B) (hr : FourPort h b C) :
    Flexible (link g a h b) (rim a b) (B.disjSum (C.disjSum univ)) := by
  refine ⟨link_total hl.total hr.total, ?_⟩
  intro w hw k
  obtain ⟨SL, HL, hSL, hBL⟩ := hl.price (fun e => w (.inl e)) (fun e => hw (.inl e))
  obtain ⟨SR, HR, hSR, hBR⟩ := hr.price (fun e => w (.inr (.inl e))) (fun e => hw (.inr (.inl e)))
  let cL : Fin 3 → ℝ := fun i => ∑ e ∈ HL i, w (.inl e)
  let cR : Fin 3 → ℝ := fun j => ∑ e ∈ HR j, w (.inr (.inl e))
  obtain ⟨i, j, hi, hj, hik, hcost⟩ := choose_across cL cR k
  let m : Bool := if w (.inr (.inr false)) ≤ w (.inr (.inr true)) then false else true
  have hm : 2 * w (.inr (.inr m)) ≤ ∑ t : Bool, w (.inr (.inr t)) := by
    rw [Fintype.sum_bool]
    dsimp [m]
    split_ifs with h <;> linarith only [h]
  obtain ⟨S, hS⟩ := link_across hi hj hr.total (hSL i) (hSR j)
  obtain ⟨T, hT⟩ := link_flat hl.total hr.total (hSL 0) (hSR 0) m
  refine ⟨across i j, S, (HL i).disjSum ((HR j).disjSum ∅),
    T, (HL 0).disjSum ((HR 0).disjSum {m}), hik, hS, hT, ?_⟩
  rw [link_sum, link_sum, link_sum, sum_empty, sum_singleton]
  rw [Fin.sum_univ_three] at hBL hBR
  dsimp only [cL, cR] at hcost
  linarith only [hBL, hBR, hcost, hm]

#print axioms link_flexible

end RailBridge.TwoPort
