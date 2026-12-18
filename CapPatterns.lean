import BridgeAverage
import CapAlternation

/-!
# The two estimates on end cycles

The four combinations have the same odd-degree vertices. A second pair
of graphs uses two copies of each rail and one full cycle.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def capEnds (A B : Equiv.Perm I) (e : Bool × I) : I × I :=
  (e.2, if e.1 then B e.2 else A e.2)

def Matches (A B : Equiv.Perm I) (T : Finset I) (S : Finset (Bool × I)) : Prop :=
  ∀ f g : I → ZMod 2,
    (∑ e ∈ S, if e.1 then g e.2 + g (B e.2) else f e.2 + f (A e.2)) =
      ∑ i ∈ T, (f i + g i)

def capSet (b : Bool) (P : Finset I) : Finset (Bool × I) :=
  P.image fun i => (b, i)

omit [Fintype I] in
private theorem mem_capSet {b : Bool} {P : Finset I} {e : Bool × I} :
    e ∈ capSet b P ↔ e.1 = b ∧ e.2 ∈ P := by
  constructor
  · intro he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact ⟨rfl, hi⟩
  · rintro ⟨he, hi⟩
    obtain ⟨_, i⟩ := e
    simp only at he
    subst he
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

omit [Fintype I] in
private theorem capSet_card (b : Bool) (P : Finset I) : (capSet b P).card = P.card := by
  apply Finset.card_image_of_injective
  intro i j h
  exact congrArg Prod.snd h

omit [Fintype I] in
private theorem capSet_disjoint (b : Bool) {P Q : Finset I} (h : Disjoint P Q) :
    Disjoint (capSet b P) (capSet b Q) := by
  rw [Finset.disjoint_left]
  intro e heP heQ
  exact Finset.disjoint_left.mp h (mem_capSet.mp heP).2 (mem_capSet.mp heQ).2

omit [Fintype I] in
private theorem capSet_union (b : Bool) (P Q : Finset I) :
    capSet b (P ∪ Q) = capSet b P ∪ capSet b Q := by
  ext e
  constructor
  · intro he
    rcases mem_capSet.mp he with ⟨heb, hePQ⟩
    rcases Finset.mem_union.mp hePQ with heP | heQ
    · exact Finset.mem_union_left _ (mem_capSet.mpr ⟨heb, heP⟩)
    · exact Finset.mem_union_right _ (mem_capSet.mpr ⟨heb, heQ⟩)
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · exact mem_capSet.mpr ⟨(mem_capSet.mp he).1,
        Finset.mem_union_left _ (mem_capSet.mp he).2⟩
    · exact mem_capSet.mpr ⟨(mem_capSet.mp he).1,
        Finset.mem_union_right _ (mem_capSet.mp he).2⟩

private theorem capSet_compl_union (b : Bool) (P : Finset I) :
    capSet b P ∪ capSet b Pᶜ = capSet b Finset.univ := by
  rw [← capSet_union]
  simp

omit [Fintype I] in
theorem capSet_false_true_disjoint (P Q : Finset I) :
    Disjoint (capSet false P) (capSet true Q) := by
  rw [Finset.disjoint_left]
  intro e heP heQ
  have := (mem_capSet.mp heP).1
  have := (mem_capSet.mp heQ).1
  simp_all

private theorem one_cap_connected (A B : Equiv.Perm I) (b : Bool)
    (hcycle : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g ((if b then B else A) i) = false) :
    Connected (capEnds A B) (capSet b Finset.univ) := by
  intro f hf i j
  by_contra hij
  have hn : PathSubtour.Nonconstant f := ⟨i, j, hij⟩
  obtain ⟨k, hk, hAk⟩ := hcycle f hn
  have hedge := hf (b, k) (by simp [mem_capSet])
  cases b <;> simp [capEnds] at hedge <;> simp_all

theorem cap_connected (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false) :
    Connected (capEnds A B) Finset.univ := by
  exact fun f hf => one_cap_connected A B false hcycleA f
    (fun e he => hf e (Finset.mem_univ e))

private theorem one_cap_erase (A B : Equiv.Perm I) (b : Bool)
    (hcycle : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g ((if b then B else A) i) = false)
    (e : Bool × I) (he : e ∈ capSet b Finset.univ) :
    Connected (capEnds A B) ((capSet b Finset.univ).erase e) := by
  have heb : e.1 = b := (mem_capSet.mp he).1
  intro f hf i j
  have hoff : ∀ k, k ≠ e.2 → f k = f ((if b then B else A) k) := by
    intro k hk
    have hmem : (b, k) ∈ (capSet b Finset.univ).erase e := by
      rw [Finset.mem_erase]
      refine ⟨?_, by simp [mem_capSet]⟩
      intro hpair
      apply hk
      have := congrArg Prod.snd hpair
      simpa using this
    have hedge := hf (b, k) hmem
    cases b <;> simp [capEnds] at hedge ⊢ <;> exact hedge
  have hconst := constant_of_cycle_eq_off (if b then B else A) hcycle e.2 f hoff
  by_contra hij
  exact hconst ⟨i, j, hij⟩

omit [Fintype I] in
theorem sum_capSet {M : Type} [AddCommMonoid M] (b : Bool) (P : Finset I)
    (f : Bool × I → M) :
    (∑ e ∈ capSet b P, f e) = ∑ i ∈ P, f (b, i) := by
  unfold capSet
  apply sum_image
  intro i _ j _ hij
  exact congrArg Prod.snd hij

omit [Fintype I] in
private theorem matches_caps (A B : Equiv.Perm I) (T P Q : Finset I)
    (hP : ∀ f : I → ZMod 2,
      (∑ i ∈ P, (f i + f (A i))) = ∑ i ∈ T, f i)
    (hQ : ∀ g : I → ZMod 2,
      (∑ i ∈ Q, (g i + g (B i))) = ∑ i ∈ T, g i) :
    Matches A B T (capSet false P ∪ capSet true Q) := by
  intro f g
  rw [Finset.sum_union (capSet_false_true_disjoint P Q),
    sum_capSet, sum_capSet]
  simp only [Bool.false_eq_true, if_false, if_true, hP f, hQ g, sum_add_distrib]

omit [DecidableEq I] in
private theorem full_boundary_zero (A : Equiv.Perm I) (f : I → ZMod 2) :
    (∑ i, (f i + f (A i))) = 0 := by
  rw [Finset.sum_add_distrib, Equiv.sum_comp A f]
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [← two_mul, htwo, zero_mul]

private theorem both_caps_univ :
    capSet (I := I) false Finset.univ ∪ capSet true Finset.univ = Finset.univ := by
  ext e
  cases he : e.1 <;> simp [mem_capSet, he]

/-- The total cap cost includes two copies of a cheapest completion. -/
def charge (A B : Equiv.Perm I) (w : Bool × I → ℝ) (P Q : Finset I) : ℝ :=
  (∑ e ∈ capSet false P ∪ capSet true Q, w e) +
    2 * fee (capEnds A B) w (capSet false P ∪ capSet true Q)

theorem four_charges (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (w : Bool × I → ℝ) (hw : ∀ e, 0 ≤ w e)
    (P Q : Finset I) (n : ℕ) (hn : 1 ≤ n)
    (hPcard : P.card ≤ n ∧ Pᶜ.card ≤ n) (hQcard : Q.card ≤ n ∧ Qᶜ.card ≤ n) :
    ∃ F : ℝ, 2 * (n : ℝ) * F ≤ ((n : ℝ) - 1) * ∑ e, w e ∧
      charge A B w P Q + charge A B w P Qᶜ +
        charge A B w Pᶜ Q + charge A B w Pᶜ Qᶜ = 2 * (∑ e, w e) + 2 * F := by
  let P₀ := capSet false P
  let P₁ := capSet false Pᶜ
  let Q₀ := capSet true Q
  let Q₁ := capSet true Qᶜ
  let F := fee (capEnds A B) w (P₀ ∪ Q₀) + fee (capEnds A B) w (P₀ ∪ Q₁) +
    fee (capEnds A B) w (P₁ ∪ Q₀) + fee (capEnds A B) w (P₁ ∪ Q₁)
  have hconnA : Connected (capEnds A B) (P₀ ∪ P₁) := by
    rw [show P₀ ∪ P₁ = capSet false Finset.univ by
      simpa [P₀, P₁] using capSet_compl_union false P]
    exact one_cap_connected A B false hcycleA
  have hconnB : Connected (capEnds A B) (Q₀ ∪ Q₁) := by
    rw [show Q₀ ∪ Q₁ = capSet true Finset.univ by
      simpa [Q₀, Q₁] using capSet_compl_union true Q]
    exact one_cap_connected A B true (by simpa using hcycleB)
  have heraseA : ∀ e ∈ P₀ ∪ P₁,
      Connected (capEnds A B) ((P₀ ∪ P₁).erase e) := by
    intro e he
    have he' : e ∈ capSet false (Finset.univ : Finset I) := by
      simpa [P₀, P₁, capSet_compl_union] using he
    simpa [P₀, P₁, capSet_compl_union] using
      one_cap_erase A B false hcycleA e he'
  have heraseB : ∀ e ∈ Q₀ ∪ Q₁,
      Connected (capEnds A B) ((Q₀ ∪ Q₁).erase e) := by
    intro e he
    have he' : e ∈ capSet true (Finset.univ : Finset I) := by
      simpa [Q₀, Q₁, capSet_compl_union] using he
    simpa [Q₀, Q₁, capSet_compl_union] using
      one_cap_erase A B true (by simpa using hcycleB) e he'
  have hfees := four_choice_fee (capEnds A B) w P₀ P₁ Q₀ Q₁ n hw hn
    (by simpa [P₀, P₁] using
      (capSet_disjoint false (show Disjoint P Pᶜ from disjoint_compl_right)))
    (by simpa [Q₀, Q₁] using
      (capSet_disjoint true (show Disjoint Q Qᶜ from disjoint_compl_right)))
    hconnA hconnB heraseA heraseB
    (by simpa [P₀, capSet_card] using hPcard.1)
    (by simpa [P₁, capSet_card] using hPcard.2)
    (by simpa [Q₀, capSet_card] using hQcard.1)
    (by simpa [Q₁, capSet_card] using hQcard.2)
  have hparts : (∑ e ∈ P₀, w e) + (∑ e ∈ P₁, w e) +
      (∑ e ∈ Q₀, w e) + (∑ e ∈ Q₁, w e) = ∑ e, w e := by
    have hPsum : (∑ e ∈ P₀, w e) + (∑ e ∈ P₁, w e) =
        ∑ e ∈ capSet false (Finset.univ : Finset I), w e := by
      rw [← Finset.sum_union (by
        simpa [P₀, P₁] using
          (capSet_disjoint false (show Disjoint P Pᶜ from disjoint_compl_right)))]
      rw [show P₀ ∪ P₁ = capSet false Finset.univ by
        simpa [P₀, P₁] using capSet_compl_union false P]
    have hQsum : (∑ e ∈ Q₀, w e) + (∑ e ∈ Q₁, w e) =
        ∑ e ∈ capSet true (Finset.univ : Finset I), w e := by
      rw [← Finset.sum_union (by
        simpa [Q₀, Q₁] using
          (capSet_disjoint true (show Disjoint Q Qᶜ from disjoint_compl_right)))]
      rw [show Q₀ ∪ Q₁ = capSet true Finset.univ by
        simpa [Q₀, Q₁] using capSet_compl_union true Q]
    calc
      (∑ e ∈ P₀, w e) + (∑ e ∈ P₁, w e) +
          (∑ e ∈ Q₀, w e) + (∑ e ∈ Q₁, w e) =
          ((∑ e ∈ P₀, w e) + (∑ e ∈ P₁, w e)) +
            ((∑ e ∈ Q₀, w e) + (∑ e ∈ Q₁, w e)) := by ring
      _ = (∑ e ∈ capSet false (Finset.univ : Finset I), w e) +
          ∑ e ∈ capSet true Finset.univ, w e := by rw [hPsum, hQsum]
      _ = ∑ e, w e := by
        rw [← Finset.sum_union (capSet_false_true_disjoint Finset.univ Finset.univ),
          both_caps_univ]
  rw [hparts] at hfees
  have hcost4 : (∑ e ∈ P₀ ∪ Q₀, w e) + (∑ e ∈ P₀ ∪ Q₁, w e) +
      (∑ e ∈ P₁ ∪ Q₀, w e) + (∑ e ∈ P₁ ∪ Q₁, w e) =
        2 * ∑ e, w e := by
    rw [Finset.sum_union (capSet_false_true_disjoint P Q),
      Finset.sum_union (capSet_false_true_disjoint P Qᶜ),
      Finset.sum_union (capSet_false_true_disjoint Pᶜ Q),
      Finset.sum_union (capSet_false_true_disjoint Pᶜ Qᶜ)]
    linarith [hparts]
  refine ⟨F, hfees, ?_⟩
  dsimp [charge, F, P₀, P₁, Q₀, Q₁] at hcost4 ⊢
  linarith only [hcost4]

theorem cap_pattern_bound (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (hcard : 3 ≤ Fintype.card I) (w : Bool × I → ℝ) (hw : ∀ e, 0 ≤ w e)
    (m b : ℝ) (T : Finset I) (hT : Even T.card)
    (hmiss : Fintype.card I ≤ T.card + 1)
    (h : ∀ S : Finset (Bool × I), Matches A B T S →
      m ≤ b + (∑ e ∈ S, w e) + 2 * fee (capEnds A B) w S) :
    ∃ F : ℝ,
      2 * (((Fintype.card I + 1) / 2 : ℕ) : ℝ) * F ≤
        ((((Fintype.card I + 1) / 2 : ℕ) : ℝ) - 1) * ∑ e, w e ∧
      4 * m ≤ 4 * b + 2 * (∑ e, w e) + 2 * F := by
  obtain ⟨P, hPA⟩ := cap_alternation_compl A hcycleA T hT
  obtain ⟨Q, hQB⟩ := cap_alternation_compl B hcycleB T hT
  have hPcard := boundary_nearly_balanced A P T hmiss
    (fun f => (hPA f).1) (fun f => (hPA f).2)
  have hQcard := boundary_nearly_balanced B Q T hmiss
    (fun g => (hQB g).1) (fun g => (hQB g).2)
  obtain ⟨F, hFC, hsum⟩ := four_charges A B hcycleA hcycleB w hw P Q
    ((Fintype.card I + 1) / 2) (by omega) hPcard hQcard
  have h00 := h _ (matches_caps A B T P Q (fun f => (hPA f).1) (fun g => (hQB g).1))
  have h01 := h _ (matches_caps A B T P Qᶜ (fun f => (hPA f).1) (fun g => (hQB g).2))
  have h10 := h _ (matches_caps A B T Pᶜ Q (fun f => (hPA f).2) (fun g => (hQB g).1))
  have h11 := h _ (matches_caps A B T Pᶜ Qᶜ (fun f => (hPA f).2) (fun g => (hQB g).2))
  refine ⟨F, hFC, ?_⟩
  unfold charge at hsum
  linarith only [h00, h01, h10, h11, hsum]

theorem full_charges (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (w : Bool × I → ℝ) (hw : ∀ e, 0 ≤ w e) :
    charge A B w univ ∅ + charge A B w ∅ univ = ∑ e, w e := by
  have hconnP := one_cap_connected A B false hcycleA
  have hconnQ := one_cap_connected A B true (by simpa using hcycleB)
  have he (b : Bool) : capSet b (∅ : Finset I) = ∅ := by simp [capSet]
  simp only [charge, he, union_empty, empty_union, fee_zero hconnP hw, fee_zero hconnQ hw,
    mul_zero, add_zero]
  rw [← sum_union (capSet_false_true_disjoint univ univ), both_caps_univ]

theorem cap_empty_bound (A B : Equiv.Perm I)
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false)
    (w : Bool × I → ℝ) (hw : ∀ e, 0 ≤ w e) (m R : ℝ)
    (h : ∀ S : Finset (Bool × I), Matches A B ∅ S →
      m ≤ 2 * R + (∑ e ∈ S, w e) + 2 * fee (capEnds A B) w S) :
    m ≤ 2 * R + (∑ e, w e) / 2 := by
  let P := capSet false (Finset.univ : Finset I)
  let Q := capSet true (Finset.univ : Finset I)
  have hmatchP : Matches A B ∅ P := by
    intro f g
    rw [sum_capSet]
    simp only [sum_empty]
    exact full_boundary_zero A f
  have hmatchQ : Matches A B ∅ Q := by
    intro f g
    rw [sum_capSet]
    simp only [sum_empty]
    exact full_boundary_zero B g
  have hcost := full_charges A B hcycleA hcycleB w hw
  have he (b : Bool) : capSet b (∅ : Finset I) = ∅ := by simp [capSet]
  simp only [charge, he, union_empty, empty_union] at hcost
  have hP := h P hmatchP
  have hQ := h Q hmatchQ
  dsimp [P, Q] at hP hQ
  linarith only [hP, hQ, hcost]

#print axioms RailBridge.cap_connected
#print axioms RailBridge.cap_pattern_bound
#print axioms RailBridge.cap_empty_bound

end

end RailBridge
