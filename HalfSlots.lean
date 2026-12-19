import FractionalCuts
import SlotRank
import Mathlib.Data.Fintype.Prod

/-!
# Half-edge slots and finite rigidity

A half-integral subtour point `x` divides the incident edges of each vertex `u` into two slots
with the relation `up u v`.
If a higher neighbor exists, the upper sum is `1`.
Also, `x` is the only symmetric matrix with zero diagonal, row sums `2`, the same zero entries,
and these unit upper sums.
Then each slot with a half-edge has two half-edges.
Thus, each vertex with no higher neighbor has an incident edge of weight not less than `1`.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

private lemma card_lt_three_entries {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (hcard : Fintype.card V < 3) (u : V) :
    (∀ v, x u v = 0 ∨ x u v = 2) ∧ ∃ v, x u v = 2 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have herase_card : (Finset.univ.erase u).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hsum : ∑ w ∈ Finset.univ.erase u, x u w = 2 := by
    have hrow := hx.row_sum u
    rw [← Finset.add_sum_erase Finset.univ (fun w => x u w) (Finset.mem_univ u),
      hx.diag_zero, zero_add] at hrow
    exact hrow
  have hcases : Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
  rcases hcases with h1 | h2
  · have hempty : Finset.univ.erase u = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.sum_empty] at hsum
    norm_num at hsum
  · have hone : (Finset.univ.erase u).card = 1 := by omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hone
    have hxw : x u w = 2 := by
      simpa [hw] using hsum
    refine ⟨fun v => ?_, w, hxw⟩
    by_cases hvu : v = u
    · left
      rw [hvu, hx.diag_zero]
    · right
      have hvmem : v ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
      rw [hw, Finset.mem_singleton] at hvmem
      rw [hvmem, hxw]

private lemma entry_le_one_of_three_le_card {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (hcard : 3 ≤ Fintype.card V) (u v : V) : x u v ≤ 1 := by
  by_cases huv : u = v
  · rw [huv, hx.diag_zero]
    norm_num
  · let U : Finset V := {u, v}
    have hU_ne : U.Nonempty := ⟨u, by simp [U]⟩
    have hU_card : U.card = 2 := Finset.card_pair huv
    have hU_univ : U ≠ Finset.univ := by
      intro h
      have hc := congrArg Finset.card h
      rw [hU_card, Finset.card_univ] at hc
      omega
    have hcut : 2 ≤ FractionalCuts.cutWeight x U := hx.subtour U hU_ne hU_univ
    rw [FractionalCuts.cutWeight_eq_two_mul_card_sub hx.row_sum U, hU_card] at hcut
    have hcross : FractionalCuts.crossWeight x U U = 2 * x u v := by
      unfold FractionalCuts.crossWeight
      simp only [U, Finset.sum_pair huv, hx.diag_zero, hx.symm v u]
      ring
    rw [hcross] at hcut
    norm_num at hcut
    linarith

private lemma entry_cases_of_le_one {r : ℝ} (hhalf : ∃ k : ℕ, 2 * r = k) (hle : r ≤ 1) :
    r = 0 ∨ r = 1 / 2 ∨ r = 1 := by
  obtain ⟨k, hk⟩ := hhalf
  have hk2_real : (k : ℝ) ≤ 2 := by linarith
  have hk2 : k ≤ 2 := by exact_mod_cast hk2_real
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · left
    norm_num at hk
    linarith
  · right
    left
    norm_num at hk
    linarith
  · right
    right
    norm_num at hk
    linarith

private lemma slot_sum_eq_one_or_two {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} {up : V → V → Prop} [DecidableRel up]
    (hrow : ∀ u, ∑ v, x u v = 2)
    (hout : ∀ u, (∃ v, up u v) → (∑ v, if up u v then x u v else 0) = 1)
    (u v : V) :
    (∑ w : V, if decide (up u w) = decide (up u v) then x u w else 0) = 1 ∨
      (∑ w : V, if decide (up u w) = decide (up u v) then x u w else 0) = 2 := by
  by_cases hup : ∃ w, up u w
  · left
    have htrue : (∑ w : V, if up u w then x u w else 0) = 1 := hout u hup
    by_cases huv : up u v
    · have hdec : decide (up u v) = true := decide_eq_true huv
      simpa [hdec] using htrue
    · have hdec : decide (up u v) = false := decide_eq_false huv
      have hsplit :
          (∑ w : V, if up u w then x u w else 0) +
            (∑ w : V, if decide (up u w) = false then x u w else 0) =
              ∑ w : V, x u w := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : up u w <;> simp [h]
      rw [hdec]
      linarith [hrow u]
  · right
    have hnone : ∀ w, ¬ up u w := fun w hw => hup ⟨w, hw⟩
    have hdec : ∀ w, decide (up u w) = false := fun w => decide_eq_false (hnone w)
    simpa [hdec] using hrow u

private lemma exists_other_half_in_slot {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} {up : V → V → Prop} [DecidableRel up]
    (hx : FractionalCuts.SubtourFeasible x)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hout : ∀ u, (∃ v, up u v) → (∑ v, if up u v then x u v else 0) = 1)
    (hcap : ∀ u v, x u v ≤ 1)
    (u v : V) (huv : x u v = 1 / 2) :
    ∃ w, w ≠ v ∧ decide (up u w) = decide (up u v) ∧ x u w = 1 / 2 := by
  by_contra hno
  push_neg at hno
  let f : V → ℝ := fun w => if decide (up u w) = decide (up u v) then x u w else 0
  let g : V → ℕ := fun w => if decide (up u w) = decide (up u v) ∧ x u w = 1 then 1 else 0
  have hfg : ∀ w ∈ Finset.univ.erase v, f w = (g w : ℝ) := by
    intro w hw
    have hne : w ≠ v := (Finset.mem_erase.mp hw).1
    by_cases hdec : decide (up u w) = decide (up u v)
    · have hnot : x u w ≠ 1 / 2 := hno w hne hdec
      rcases entry_cases_of_le_one (hhalf u w) (hcap u w) with h0 | h12 | h1
      · simp [f, g, hdec, h0]
      · exact (hnot h12).elim
      · simp [f, g, hdec, h1]
    · dsimp only [f, g]
      rw [if_neg hdec, if_neg (fun h => hdec h.1)]
      norm_num
  let M : ℕ := ∑ w ∈ Finset.univ.erase v, g w
  have hsum_erase : (∑ w ∈ Finset.univ.erase v, f w) = (M : ℝ) := by
    rw [Finset.sum_congr rfl hfg]
    simp [M]
  have hsum_all : (∑ w : V, f w) = 1 / 2 + (M : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v), hsum_erase]
    simp [f, huv]
  rcases slot_sum_eq_one_or_two hx.row_sum hout u v with h1 | h2
  · have hcast : ((2 * M : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
      push_cast
      linarith [hsum_all, h1]
    have hnat : 2 * M = 1 := Nat.cast_injective hcast
    omega
  · have hcast : ((2 * M : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by
      push_cast
      linarith [hsum_all, h2]
    have hnat : 2 * M = 3 := Nat.cast_injective hcast
    omega

/-- Each slot with a half-edge has two half-edges. -/
theorem half_slot_card_eq_two
    {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} {up : V → V → Prop} [DecidableRel up]
    (hx : FractionalCuts.SubtourFeasible x)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hout : ∀ u, (∃ v, up u v) → (∑ v, if up u v then x u v else 0) = 1)
    (hr : ∀ y : V → V → ℝ,
      (∀ u v, y u v = y v u) →
      (∀ u, y u u = 0) →
      (∀ u, ∑ v, y u v = 2) →
      (∀ u v, x u v = 0 → y u v = 0) →
      (∀ u, (∃ v, up u v) → (∑ v, if up u v then y u v else 0) = 1) →
      y = x)
    {u v : V} (huv : x u v = 1 / 2) :
    (Finset.univ.filter fun w : V =>
      decide (up u w) = decide (up u v) ∧ x u w = 1 / 2).card = 2 := by
  by_cases hcard : Fintype.card V < 3
  · rcases (card_lt_three_entries hx hcard u).1 v with h0 | h2 <;> linarith
  have hcap : ∀ a b, x a b ≤ 1 := entry_le_one_of_three_le_card hx (by omega)
  let E := {e : V × V // x e.1 e.2 = 1 / 2}
  letI : Fintype E := Subtype.fintype (fun e : V × V => x e.1 e.2 = 1 / 2)
  let rev : E → E := fun e => ⟨(e.val.2, e.val.1), by rw [hx.symm]; exact e.property⟩
  let slot : E → V × Bool := fun e => (e.val.1, decide (up e.val.1 e.val.2))
  have hi : Function.Involutive rev := by
    intro e
    ext <;> rfl
  have hn : ∀ e : E, rev e ≠ e := by
    intro e heq
    have h12 : e.val.2 = e.val.1 := congrArg (fun z : E => z.val.1) heq
    have hhalf_e := e.property
    rw [← h12, hx.diag_zero] at hhalf_e
    norm_num at hhalf_e
  have hpair : ∀ e : E, ∃ g : E, g ≠ e ∧ slot g = slot e := by
    intro e
    obtain ⟨w, hwne, hdec, hxw⟩ :=
      exists_other_half_in_slot hx hhalf hout hcap e.val.1 e.val.2 e.property
    refine ⟨⟨(e.val.1, w), hxw⟩, ?_, ?_⟩
    · intro h
      exact hwne (congrArg (fun z : E => z.val.2) h)
    · simp [slot, hdec]
  have hrigid : ∀ d : E → ℝ, (∀ e, d (rev e) = d e) →
      (∀ p : V × Bool, ∑ e : E, (if slot e = p then d e else 0) = 0) → ∀ e, d e = 0 := by
    intro d hdsym hdslot
    let δ : V → V → ℝ := fun a b => if h : x a b = 1 / 2 then d ⟨(a, b), h⟩ else 0
    let y : V → V → ℝ := fun a b => x a b + δ a b
    have hδslot : ∀ a b, (∑ w : V, if decide (up a w) = b then δ a w else 0) = 0 := by
      intro a b
      refine Eq.trans ?_ (hdslot (a, b))
      have hlhs :
          (∑ w : V, if decide (up a w) = b then δ a w else 0) =
            ∑ w ∈ Finset.univ.filter (fun w : V => decide (up a w) = b ∧ x a w = 1 / 2), δ a w := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hb : decide (up a w) = b
        · by_cases hx12 : x a w = 1 / 2
          · rw [if_pos hb, if_pos ⟨hb, hx12⟩]
          · dsimp only [δ]
            rw [if_pos hb, dif_neg hx12, if_neg (fun h => hx12 h.2)]
        · rw [if_neg hb, if_neg (fun h => hb h.1)]
      have hrhs :
          (∑ e : E, if slot e = (a, b) then d e else 0) =
            ∑ e ∈ Finset.univ.filter (fun e : E => slot e = (a, b)), d e := by
        rw [Finset.sum_filter]
      rw [hlhs, hrhs]
      refine Finset.sum_bij (fun w hw => (⟨(a, w), (Finset.mem_filter.mp hw).2.2⟩ : E))
        ?_ ?_ ?_ ?_
      · intro w hw
        have hmem := (Finset.mem_filter.mp hw).2
        simp [slot, hmem.1]
      · intro w₁ _ w₂ _ h
        exact congrArg (fun z : E => z.val.2) h
      · intro e he
        have hslot_e : slot e = (a, b) := (Finset.mem_filter.mp he).2
        have hfst : e.val.1 = a := congrArg Prod.fst hslot_e
        have hsnd : decide (up e.val.1 e.val.2) = b := congrArg Prod.snd hslot_e
        have hxw : x a e.val.2 = 1 / 2 := by
          rw [← hfst]
          exact e.property
        have hdec : decide (up a e.val.2) = b := by
          rw [← hfst]
          exact hsnd
        refine ⟨e.val.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec, hxw⟩, ?_⟩
        ext
        · exact hfst.symm
        · rfl
      · intro w hw
        have hxw : x a w = 1 / 2 := (Finset.mem_filter.mp hw).2.2
        simp [δ, hxw]
    have hysym : ∀ a b, y a b = y b a := by
      intro a b
      refine congrArg₂ (· + ·) (hx.symm a b) ?_
      dsimp only [δ]
      by_cases h : x b a = 1 / 2
      · have h' : x a b = 1 / 2 := by
          rw [hx.symm]
          exact h
        rw [dif_pos h', dif_pos h]
        have hrev : rev ⟨(b, a), h⟩ = ⟨(a, b), h'⟩ := by
          ext <;> rfl
        have hd_eq : d ⟨(a, b), h'⟩ = d ⟨(b, a), h⟩ := by
          rw [← hrev]
          exact hdsym ⟨(b, a), h⟩
        rw [hd_eq]
      · have h' : ¬ x a b = 1 / 2 := by
          rw [hx.symm]
          exact h
        rw [dif_neg h', dif_neg h]
    have hydiag : ∀ a, y a a = 0 := by
      intro a
      dsimp only [y, δ]
      rw [dif_neg (by rw [hx.diag_zero]; norm_num), hx.diag_zero, add_zero]
    have hyrow : ∀ a, ∑ w, y a w = 2 := by
      intro a
      dsimp only [y]
      rw [Finset.sum_add_distrib, hx.row_sum a]
      have hsumδ :
          (∑ w : V, δ a w) =
            (∑ w : V, if decide (up a w) = true then δ a w else 0) +
              (∑ w : V, if decide (up a w) = false then δ a w else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        cases decide (up a w) <;> simp
      rw [hsumδ, hδslot a true, hδslot a false]
      norm_num
    have hysupp : ∀ a b, x a b = 0 → y a b = 0 := by
      intro a b h0
      dsimp only [y, δ]
      rw [dif_neg (by linarith [h0]), h0, add_zero]
    have hyout : ∀ a, (∃ w, up a w) → (∑ w, if up a w then y a w else 0) = 1 := by
      intro a ha
      have hsplit :
          (∑ w : V, if up a w then y a w else 0) =
            (∑ w : V, if up a w then x a w else 0) +
              (∑ w : V, if decide (up a w) = true then δ a w else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : up a w <;> simp [y, h]
      rw [hsplit, hout a ha, hδslot a true, add_zero]
    have hyx : y = x := hr y hysym hydiag hyrow hysupp hyout
    intro e
    have hval := congrFun (congrFun hyx e.val.1) e.val.2
    dsimp only [y, δ] at hval
    rw [dif_pos e.property] at hval
    linarith
  have hcard_e := slot_rank rev slot hi hn hpair hrigid ⟨(u, v), huv⟩
  rw [← hcard_e]
  refine Finset.card_bij (fun w hw => (⟨(u, w), (Finset.mem_filter.mp hw).2.2⟩ : E))
    ?_ ?_ ?_
  · intro w hw
    have hmem := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext rfl hmem.1⟩
  · intro w₁ _ w₂ _ h
    exact congrArg (fun z : E => z.val.2) h
  · intro g hg
    have hslot_g : slot g = slot ⟨(u, v), huv⟩ := (Finset.mem_filter.mp hg).2
    have hfst : g.val.1 = u := congrArg Prod.fst hslot_g
    have hsnd : decide (up g.val.1 g.val.2) = decide (up u v) := congrArg Prod.snd hslot_g
    have hxw : x u g.val.2 = 1 / 2 := by
      rw [← hfst]
      exact g.property
    have hdec : decide (up u g.val.2) = decide (up u v) := by
      simpa [hfst] using hsnd
    refine ⟨g.val.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec, hxw⟩, ?_⟩
    ext
    · exact hfst.symm
    · rfl

/-- Each vertex with no higher neighbor has an incident edge of weight not less than `1`. -/
theorem exists_ge_one_of_no_higher
    {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} {up : V → V → Prop} [DecidableRel up]
    (hx : FractionalCuts.SubtourFeasible x)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hout : ∀ u, (∃ v, up u v) → (∑ v, if up u v then x u v else 0) = 1)
    (hr : ∀ y : V → V → ℝ,
      (∀ u v, y u v = y v u) →
      (∀ u, y u u = 0) →
      (∀ u, ∑ v, y u v = 2) →
      (∀ u v, x u v = 0 → y u v = 0) →
      (∀ u, (∃ v, up u v) → (∑ v, if up u v then y u v else 0) = 1) →
      y = x)
    (u : V) (hu : ¬ ∃ v, up u v) :
    ∃ v, 1 ≤ x u v := by
  by_cases hcard : Fintype.card V < 3
  · obtain ⟨v, hv⟩ := (card_lt_three_entries hx hcard u).2
    exact ⟨v, by linarith⟩
  have hcap : ∀ a b, x a b ≤ 1 := entry_le_one_of_three_le_card hx (by omega)
  by_contra hno
  push_neg at hno
  have h012 : ∀ w : V, x u w = 0 ∨ x u w = 1 / 2 := by
    intro w
    rcases entry_cases_of_le_one (hhalf u w) (hcap u w) with h0 | h12 | h1
    · exact Or.inl h0
    · exact Or.inr h12
    · linarith [hno w]
  have hex : ∃ v : V, x u v = 1 / 2 := by
    by_contra hnone
    push_neg at hnone
    have hzero : ∀ w : V, x u w = 0 := fun w => (h012 w).resolve_right (hnone w)
    have hrow := hx.row_sum u
    simp [hzero] at hrow
  obtain ⟨v, hv⟩ := hex
  have hslot := half_slot_card_eq_two hx hhalf hout hr hv
  have hnone_up : ∀ w : V, ¬ up u w := fun w hw => hu ⟨w, hw⟩
  have hfilt :
      Finset.univ.filter (fun w : V => x u w = 1 / 2) =
        Finset.univ.filter (fun w : V => decide (up u w) = decide (up u v) ∧ x u w = 1 / 2) := by
    ext w
    simp [hnone_up]
  have hrow := hx.row_sum u
  have hsum :
      (∑ w : V, x u w) =
        ∑ w ∈ Finset.univ.filter (fun w : V => x u w = 1 / 2), (1 / 2 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases h012 w with h0 | h12
    · rw [h0, if_neg (by norm_num)]
    · rw [h12, if_pos rfl]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hfilt, hslot] at hrow
  norm_num at hrow

#print axioms half_slot_card_eq_two
#print axioms exists_ge_one_of_no_higher

end TightChain
