import ZeroTour

/-!
Node roles identify the all-false successor from local arc data.
-/

namespace XorTour

open XorExpansion Node

noncomputable section

variable {n : ℕ}

private def zeroDirection : Block n → Bool
  | .inl _ => true
  | .inr (_, p) => decide (p = (false, false))

/-- The structural role of a graph node. -/
def tag : Node n → ℕ
  | terminal v side => if zeroDirection v = side then 1 else 0
  | guardNode _ _ => 2
  | left _ => 3
  | right (.inl _, _) => 4
  | right (.inr (_, p), _) => if p = (false, false) then 5 else 6
  | clause _ => 7

/-- The role requested by the all-false successor of `u`. -/
def request (P : Ports n) (u : Node n) : ℕ :=
  tag (step P (fun _ => false) (fun _ => false) u)

/-- A selector can use its direct left-to-right shortcut. -/
def shortcut (u v : Node n) : Prop :=
  ∃ (i : Eqn n) (p : Pair) (j : Fin 16),
    u = left (.inr (i, p), j) ∧ v = right (.inr (i, p), j)

/-- Each role is less than eight. -/
theorem tag_lt (u : Node n) : tag u < 8 := by
  cases u with
  | terminal v side => simp [tag]; split <;> omega
  | guardNode => simp [tag]
  | left => simp [tag]
  | right w =>
      rcases w with ⟨v | ⟨i, p⟩, j⟩ <;> simp [tag]
      split <;> omega
  | clause => simp [tag]

private theorem direction_zero (P : Ports n) (v : Block n) :
    direction P (fun _ => false) v = zeroDirection v := by
  rcases v with v | ⟨i, p⟩
  · rfl
  · simp [direction, zeroDirection, chosen]

private theorem input_place (P : Ports n) (v : Var n) (j : Fin 16) :
    ∃ q, place P (fun _ => false) (fun _ => false) q = (.inl v, j) := by
  rcases v with ⟨t, k⟩
  let i : Eqn n := (j, (P (t, j)).symm k)
  refine ⟨(i, some t), ?_⟩
  fin_cases t <;> simp [i, place, chosen, bit, port]

private theorem selector_place_iff (P : Ports n) (i : Eqn n) (p : Pair) (j : Fin 16) :
    (∃ q, place P (fun _ => false) (fun _ => false) q = (.inr (i, p), j)) ↔
      p = (false, false) ∧ j = label none := by
  constructor
  · rintro ⟨⟨q, t⟩, hq⟩
    fin_cases t <;> simp [place, chosen, bit] at hq
    exact ⟨hq.1.2.symm, hq.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(i, none), by simp [place, chosen]⟩

private theorem tag_via_input (P : Ports n) (v : Var n) (j : Fin 16) (u : Node n) :
    tag (via P (fun _ => false) (fun _ => false) (.inl v, j) u) = 7 := by
  obtain ⟨q, hq⟩ := input_place P v j
  rw [via_eq P (fun _ => false) (fun _ => false) hq]
  rfl

private theorem tag_via_selector (P : Ports n) (i : Eqn n) (p : Pair) (j : Fin 16)
    (u : Node n) :
    tag (via P (fun _ => false) (fun _ => false) (.inr (i, p), j) u) =
      if p = (false, false) ∧ j = label none then 7 else tag u := by
  by_cases h : p = (false, false) ∧ j = label none
  · obtain ⟨q, hq⟩ := (selector_place_iff P i p j).mpr h
    rw [via_eq P (fun _ => false) (fun _ => false) hq, if_pos h]
    rfl
  · have hn : ¬∃ q, place P (fun _ => false) (fun _ => false) q = (.inr (i, p), j) :=
      mt (selector_place_iff P i p j).mp h
    rw [via_none P (fun _ => false) (fun _ => false) hn, if_neg h]

/-- The requested role is independent of the port permutations. -/
theorem request_independent (P P' : Ports n) (u : Node n) :
    request P u = request P' u := by
  cases u with
  | terminal v side => simp [request, step, direction_zero, tag]
  | guardNode v k => simp [request, step, direction_zero, tag]
  | left w =>
      rcases w with ⟨v | ⟨i, p⟩, j⟩
      · simp [request, step, direction_zero, zeroDirection, tag_via_input]
      · by_cases hp : p = (false, false)
        · simp only [request, step, direction_zero, zeroDirection, hp, decide_true, if_pos]
          rw [tag_via_selector, tag_via_selector]
        · simp [request, step, direction_zero, tag, zeroDirection, hp]
  | right w =>
      rcases w with ⟨v | ⟨i, p⟩, j⟩
      · simp [request, step, direction_zero, zeroDirection, tag]
      · by_cases hp : p = (false, false)
        · simp [request, step, direction_zero, tag, zeroDirection, hp]
        · simp only [request, step, direction_zero, zeroDirection, hp, decide_false, if_false]
          simp only [Bool.false_eq_true, if_false]
          rw [tag_via_selector, tag_via_selector]
  | clause q =>
      rcases q with ⟨i, t⟩
      fin_cases t <;> simp [request, step, place, chosen, bit, direction_zero,
        zeroDirection, tag]

private theorem adjacent_eq_following {v w : Block n} (h : adjacent v w) :
    w = following v := by
  unfold following
  split
  · rename_i hn
    apply (Fintype.equivFin _).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change blockNo w = blockNo v + 1
    rcases h with h | h
    · exact h.symm
    · omega
  · rename_i hn
    apply (Fintype.equivFin _).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change blockNo w = 0
    rcases h with h | h
    · exact (hn (h ▸ blockNo_lt w)).elim
    · exact h.2

private theorem tag_prev_ne_tag_post (v : Block n) (k : Fin 17) :
    tag (prev v k) ≠ tag (post v k) := by
  intro h
  rcases prev_kind v k with hp | ⟨j, _, hp⟩
  · rcases post_kind v k with hq | ⟨l, _, hq⟩
    · rw [hp, hq] at h
      cases hz : zeroDirection v <;> simp [tag, hz] at h
    · rw [hp, hq] at h
      simp only [tag] at h
      split at h <;> omega
  · rcases post_kind v k with hq | ⟨l, _, hq⟩
    · rw [hp, hq] at h
      rcases v with v | ⟨i, p⟩
      · simp only [tag] at h
        split at h <;> omega
      · simp only [tag] at h
        split at h <;> split at h <;> omega
    · rw [hp, hq] at h
      rcases v with v | ⟨i, p⟩
      · simp [tag] at h
      · simp only [tag] at h
        split at h <;> omega

private theorem terminal_eq_prev {w v : Block n} {side : Bool} {k : Fin 17}
    (h : terminal w side = prev v k) : w = v ∧ side = false ∧ k = 0 := by
  cases k using Fin.cases with
  | zero => simpa [prev] using h
  | succ j => simp [prev_succ] at h

private theorem terminal_eq_post {w v : Block n} {side : Bool} {k : Fin 17}
    (h : terminal w side = post v k) : w = v ∧ side = true ∧ k = Fin.last 16 := by
  cases k using Fin.lastCases with
  | last =>
      rw [post_last] at h
      injection h with hw hs
      exact ⟨hw, hs, rfl⟩
  | cast j => simp [post_cast] at h

private theorem zero_step_allowed [NeZero n] (P : Ports n) (b : Eqn n → Bool)
    (u : Node n) :
    Arc P b u (step P (fun _ => false) (fun _ => false) u) ∨
      shortcut u (step P (fun _ => false) (fun _ => false) u) := by
  rcases zero_step_support P b u with h | ⟨i, _, h⟩
  · exact .inl h
  · right
    refine ⟨i, (false, false), label (some 2), ?_, ?_⟩
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

private theorem tag_right_ne_two (w : Cell n) : tag (right w) ≠ 2 := by
  rcases w with ⟨v | ⟨i, p⟩, j⟩
  · simp [tag]
  · simp only [tag]
    split <;> omega

private theorem tag_right_ne_seven (w : Cell n) : tag (right w) ≠ 7 := by
  rcases w with ⟨v | ⟨i, p⟩, j⟩
  · simp [tag]
  · simp only [tag]
    split <;> omega

/-- An allowed target with the requested role is the all-false successor. -/
theorem target_unique [NeZero n] (P : Ports n) (b : Eqn n → Bool) (u v : Node n)
    (ha : Arc P b u v ∨ shortcut u v) (ht : tag v = request P u) :
    v = step P (fun _ => false) (fun _ => false) u := by
  cases u with
  | terminal w side =>
      rcases ha with harc | hshort
      · by_cases hd : zeroDirection w = side
        · simp [request, step, direction_zero, hd] at ht ⊢
          cases v with
          | terminal z t =>
              simp only [Arc] at harc
              have hz := adjacent_eq_following harc
              subst z
              simp only [tag] at ht
              split at ht
              · norm_num at ht
              · cases h : zeroDirection (following w) <;> cases t <;> simp_all
          | guardNode => norm_num [tag] at ht
          | left => simp [Arc] at harc
          | right => simp [Arc] at harc
          | clause => simp [Arc] at harc
        · have hstep : step P (fun _ => false) (fun _ => false) (terminal w side) =
              guardNode w (if side then Fin.last 16 else 0) := by
              simp [step, direction_zero, hd]
          rw [hstep]
          cases v with
          | terminal =>
              simp only [tag, request, step, direction_zero, hd] at ht
              split at ht <;> norm_num at ht
          | guardNode z k =>
              rw [guard_in] at harc
              rcases harc with h | h
              · obtain ⟨rfl, rfl, rfl⟩ := terminal_eq_prev h
                rfl
              · obtain ⟨rfl, rfl, rfl⟩ := terminal_eq_post h
                rfl
          | left => simp [Arc] at harc
          | right => simp [Arc] at harc
          | clause => simp [Arc] at harc
      · rcases hshort with ⟨i, p, j, h, _⟩
        simp at h
  | guardNode w k =>
      rcases ha with harc | hshort
      · rw [guard_out] at harc
        by_cases hd : zeroDirection w = true
        · have hstep : step P (fun _ => false) (fun _ => false) (guardNode w k) = post w k := by
            simp [step, direction_zero, hd]
          rw [hstep]
          have ht' : tag v = tag (post w k) := by simpa [request, step, direction_zero, hd] using ht
          rcases harc with rfl | rfl
          · exact (tag_prev_ne_tag_post w k ht').elim
          · rfl
        · have hstep : step P (fun _ => false) (fun _ => false) (guardNode w k) = prev w k := by
            simp [step, direction_zero, hd]
          rw [hstep]
          have ht' : tag v = tag (prev w k) := by simpa [request, step, direction_zero, hd] using ht
          rcases harc with rfl | rfl
          · rfl
          · exact (tag_prev_ne_tag_post w k ht'.symm).elim
      · rcases hshort with ⟨i, p, j, h, _⟩
        simp at h
  | left w =>
      let z := step P (fun _ => false) (fun _ => false) (left w)
      have hzAllowed : Arc P b (left w) z ∨ shortcut (left w) z :=
        zero_step_allowed P b (left w)
      have hzTag : tag z = request P (left w) := rfl
      have classify (y : Node n) (hy : Arc P b (left w) y ∨ shortcut (left w) y) :
          y = guardNode w.1 w.2.castSucc ∨ y = right w ∨
            ∃ q, y = clause q ∧ Attach P b w q := by
        rcases hy with hy | hy
        · rcases from_left hy with hg | hr | hc
          · exact .inl hg
          · exact .inr (.inl hr.1)
          · exact .inr (.inr hc)
        · rcases hy with ⟨i, p, j, hu, hv⟩
          injection hu with hw
          subst w
          exact .inr (.inl hv)
      rcases classify v ha with hv | hv | ⟨q, hv, hq⟩ <;>
        rcases classify z hzAllowed with hz | hz | ⟨q', hz, hq'⟩
      · change v = z
        exact hv.trans hz.symm
      · have heq := ht.trans hzTag.symm
        rw [hv, hz] at heq
        exact (tag_right_ne_two w heq.symm).elim
      · have heq := ht.trans hzTag.symm
        rw [hv, hz] at heq
        norm_num [tag] at heq
      · have heq := ht.trans hzTag.symm
        rw [hv, hz] at heq
        exact (tag_right_ne_two w heq).elim
      · change v = z
        exact hv.trans hz.symm
      · have heq := ht.trans hzTag.symm
        rw [hv, hz] at heq
        exact (tag_right_ne_seven w heq).elim
      · have heq := ht.trans hzTag.symm
        rw [hv, hz] at heq
        norm_num [tag] at heq
      · have heq := ht.trans hzTag.symm
        rw [hv, hz] at heq
        exact (tag_right_ne_seven w heq.symm).elim
      · change v = z
        exact (hv.trans (congrArg clause (unique_attach P b hq hq'))).trans hz.symm
  | right w =>
      have hzAllowed := zero_step_allowed P b (right w)
      have hzArc : Arc P b (right w) (step P (fun _ => false) (fun _ => false) (right w)) :=
        hzAllowed.resolve_right (by simp [shortcut])
      rcases ha with harc | hshort
      · rcases from_right harc with hv | hv <;>
          rcases from_right hzArc with hz | hz
        · exact hv.trans hz.symm
        · have heq : tag v =
              tag (step P (fun _ => false) (fun _ => false) (right w)) := by
              simpa [request] using ht
          rw [hv, hz] at heq
          norm_num [tag] at heq
        · have heq : tag v =
              tag (step P (fun _ => false) (fun _ => false) (right w)) := by
              simpa [request] using ht
          rw [hv, hz] at heq
          norm_num [tag] at heq
        · exact hv.trans hz.symm
      · simp [shortcut] at hshort
  | clause q =>
      rcases ha with harc | hshort
      · cases v with
        | terminal => simp [Arc] at harc
        | guardNode =>
            rcases q with ⟨i, t⟩
            fin_cases t <;>
              simp [request, step, place, chosen, bit, direction_zero, zeroDirection, tag] at ht
        | left => simp [Arc] at harc
        | right w =>
            simp only [Arc] at harc
            rcases q with ⟨i, t⟩
            fin_cases t
            · rcases w with ⟨v | ⟨j, p⟩, k⟩
              · simp [tag, request, step, place, chosen, direction_zero, zeroDirection] at ht
              · simp only [Attach] at harc
                obtain ⟨hji, hk, _⟩ := harc
                subst j
                simp [tag, request, step, place, chosen, direction_zero, zeroDirection] at ht
                have hp : p = (false, false) := ht
                subst p
                simp [hk, step, place, chosen, direction_zero, zeroDirection]
            · rcases w with ⟨v | ⟨j, p⟩, k⟩
              · simp only [Attach] at harc
                obtain ⟨s, hs, hv, hk⟩ := harc
                cases Option.some.inj hs
                subst v
                simp [step, place, chosen, bit, direction_zero, zeroDirection, hk]
              · simp [tag, request, step, place, chosen, bit, direction_zero,
                  zeroDirection] at ht
                split at ht <;> omega
            · rcases w with ⟨v | ⟨j, p⟩, k⟩
              · simp only [Attach] at harc
                obtain ⟨s, hs, hv, hk⟩ := harc
                cases Option.some.inj hs
                subst v
                simp [step, place, chosen, bit, direction_zero, zeroDirection, hk]
              · simp [tag, request, step, place, chosen, bit, direction_zero,
                  zeroDirection] at ht
                split at ht <;> omega
            · rcases w with ⟨v | ⟨j, p⟩, k⟩
              · simp only [Attach] at harc
                obtain ⟨s, hs, hv, hk⟩ := harc
                cases Option.some.inj hs
                subst v
                simp [step, place, chosen, bit, direction_zero, zeroDirection, hk]
              · simp [tag, request, step, place, chosen, bit, direction_zero,
                  zeroDirection] at ht
                split at ht <;> omega
        | clause => simp [Arc] at harc
      · simp [shortcut] at hshort

#print axioms tag
#print axioms request
#print axioms shortcut
#print axioms tag_lt
#print axioms request_independent
#print axioms target_unique

end

end XorTour
