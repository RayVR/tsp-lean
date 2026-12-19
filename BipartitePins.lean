import LongCuts
import RegularMatching

/-!
# Bipartite multigraph of a pin system

Each bipartite pin system gives a 4-regular bipartite multigraph on the two
sides of the bipartition and one root vertex `none`.
The inverse of `pinList` sends each vertex port to its incident edge.
If the shore obeys `LongCuts`, each cut of this multigraph has a minimum of
four edges.
-/

namespace CutParityLaw

open Finset

noncomputable section

private def edgeOf {B : Type} : Fin 4 ⊕ B × Bool → Fin 4 ⊕ B
  | .inl j => .inl j
  | .inr (b, _) => .inr b

private def leftPin {I B : Type} (e : B → (I × Fin 4) × (I × Fin 4)) (f : I → Bool) :
    Fin 4 ⊕ B → Fin 4 ⊕ B × Bool
  | .inl j => .inl j
  | .inr b => if f (e b).1.1 then .inr (b, false) else .inr (b, true)

private def rightPin {I B : Type} (e : B → (I × Fin 4) × (I × Fin 4)) (f : I → Bool)
    (b : B) : Fin 4 ⊕ B × Bool :=
  if f (e b).1.1 then .inr (b, true) else .inr (b, false)

private theorem leftPin_true {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    {f : I → Bool} (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (d : Fin 4 ⊕ B) :
    f (pinList u e (leftPin e f d)).1 = true := by
  cases d with
  | inl j => exact hf j
  | inr b =>
    have hne := he b
    cases h1 : f (e b).1.1 <;> cases h2 : f (e b).2.1 <;>
      simp [leftPin, pinList, h1, h2] at hne ⊢

private theorem rightPin_false {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    {f : I → Bool} (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1) (b : B) :
    f (pinList u e (rightPin e f b)).1 = false := by
  have hne := he b
  cases h1 : f (e b).1.1 <;> cases h2 : f (e b).2.1 <;>
    simp [rightPin, pinList, h1, h2] at hne ⊢

private theorem edgeOf_leftPin {I B : Type} (e : B → (I × Fin 4) × (I × Fin 4))
    (f : I → Bool) (d : Fin 4 ⊕ B) :
    edgeOf (leftPin e f d) = d := by
  cases d with
  | inl j => rfl
  | inr b => cases h : f (e b).1.1 <;> simp [edgeOf, leftPin, h]

private theorem edgeOf_rightPin {I B : Type} (e : B → (I × Fin 4) × (I × Fin 4))
    (f : I → Bool) (b : B) :
    edgeOf (rightPin e f b) = .inr b := by
  cases h : f (e b).1.1 <;> simp [edgeOf, rightPin, h]

private theorem leftPin_edgeOf {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    {f : I → Bool} (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (x : Fin 4 ⊕ B × Bool) (hx : f (pinList u e x).1 = true) :
    leftPin e f (edgeOf x) = x := by
  rcases x with j | ⟨b, s⟩
  · rfl
  · cases s
    · simp only [pinList] at hx
      simp [edgeOf, leftPin, hx]
    · simp only [pinList] at hx
      have h1 : f (e b).1.1 = false := by
        have hne := he b
        cases h : f (e b).1.1 <;> simp [h, hx] at hne ⊢
      simp [edgeOf, leftPin, h1]

private theorem rightPin_edgeOf {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    {f : I → Bool} (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (x : Fin 4 ⊕ B × Bool) (hx : f (pinList u e x).1 = false) :
    ∃ b, edgeOf x = .inr b ∧ rightPin e f b = x := by
  rcases x with j | ⟨b, s⟩
  · simp only [pinList] at hx
    rw [hf j] at hx
    exact Bool.noConfusion hx
  · refine ⟨b, rfl, ?_⟩
    cases s
    · simp only [pinList] at hx
      simp [rightPin, hx]
    · simp only [pinList] at hx
      have h1 : f (e b).1.1 = true := by
        have hne := he b
        cases h : f (e b).1.1 <;> simp [h, hx] at hne ⊢
      simp [rightPin, h1]

/-- Give the left and right ends of each edge in the bipartite multigraph. -/
def pinsEnds {I B : Type} {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1) :
    Fin 4 ⊕ B → { i : I // f i = true } × Option { i : I // f i = false }
  | .inl j => (⟨(u j).1, hf j⟩, none)
  | .inr b =>
      (⟨(pinList u e (leftPin e f (.inr b))).1, leftPin_true hf he (.inr b)⟩,
        some ⟨(pinList u e (rightPin e f b)).1, rightPin_false he b⟩)

/-- Give the edge incident to port `j` of vertex `i`. -/
def pinsPin {I B : Type} {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (i : I) (j : Fin 4) : Fin 4 ⊕ B :=
  edgeOf ((Equiv.ofBijective (pinList u e) hu).symm (i, j))

private theorem pinsEnds_fst_val {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (d : Fin 4 ⊕ B) :
    ((pinsEnds f hf he d).1 : I) = (pinList u e (leftPin e f d)).1 := by
  cases d <;> rfl

/-- Each root edge connects `(u j).1` to `none`. -/
theorem pinsEnds_inl {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (j : Fin 4) :
    pinsEnds f hf he (.inl j) = (⟨(u j).1, hf j⟩, none) :=
  rfl

/-- The first vertex of a root edge is `(u j).1`. -/
theorem pinsEnds_inl_fst {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (j : Fin 4) :
    (pinsEnds f hf he (.inl j)).1 = ⟨(u j).1, hf j⟩ :=
  rfl

/-- The second vertex of a root edge is `none`. -/
theorem pinsEnds_inl_snd {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (j : Fin 4) :
    (pinsEnds f hf he (.inl j)).2 = none :=
  rfl

/-- Each internal edge has a right end different from `none`. -/
theorem pinsEnds_inr_snd_ne_none {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (b : B) :
    (pinsEnds f hf he (.inr b)).2 ≠ none :=
  Option.some_ne_none _

/-- The two ends of an internal edge agree with the two ends of `e b`. -/
theorem pinsEnds_inr_eq {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (b : B) :
    ∃ y : { i : I // f i = false },
      (pinsEnds f hf he (.inr b)).2 = some y ∧
      (((pinsEnds f hf he (.inr b)).1.1 = (e b).1.1 ∧ y.1 = (e b).2.1) ∨
        ((pinsEnds f hf he (.inr b)).1.1 = (e b).2.1 ∧ y.1 = (e b).1.1)) := by
  refine ⟨⟨(pinList u e (rightPin e f b)).1, rightPin_false he b⟩, rfl, ?_⟩
  cases h1 : f (e b).1.1
  · right
    simp [pinsEnds, leftPin, rightPin, pinList, h1]
  · left
    simp [pinsEnds, leftPin, rightPin, pinList, h1]

/-- The pin map sends external pin `u j` to root edge `.inl j`. -/
theorem pinsPin_root {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (j : Fin 4) :
    pinsPin hu (u j).1 (u j).2 = .inl j := by
  let ePin := Equiv.ofBijective (pinList u e) hu
  have hsymm : ePin.symm (u j) = .inl j := ePin.symm_apply_apply (.inl j)
  change edgeOf (ePin.symm ((u j).1, (u j).2)) = .inl j
  rw [Prod.mk.eta, hsymm]
  rfl

/-- The pin map sends `(e b).1` to internal edge `.inr b`. -/
theorem pinsPin_edge_fst {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (b : B) :
    pinsPin hu (e b).1.1 (e b).1.2 = .inr b := by
  let ePin := Equiv.ofBijective (pinList u e) hu
  have hsymm : ePin.symm (e b).1 = .inr (b, false) := ePin.symm_apply_apply (.inr (b, false))
  change edgeOf (ePin.symm ((e b).1.1, (e b).1.2)) = .inr b
  rw [Prod.mk.eta, hsymm]
  rfl

/-- The pin map sends `(e b).2` to internal edge `.inr b`. -/
theorem pinsPin_edge_snd {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (b : B) :
    pinsPin hu (e b).2.1 (e b).2.2 = .inr b := by
  let ePin := Equiv.ofBijective (pinList u e) hu
  have hsymm : ePin.symm (e b).2 = .inr (b, true) := ePin.symm_apply_apply (.inr (b, true))
  change edgeOf (ePin.symm ((e b).2.1, (e b).2.2)) = .inr b
  rw [Prod.mk.eta, hsymm]
  rfl

/-- For a vertex on the `true` side, `pinsPin hu i j` has left end `i`. -/
theorem pinsEnds_pin_true {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    {i : I} (hi : f i = true) (j : Fin 4) :
    (pinsEnds f hf he (pinsPin hu i j)).1 = ⟨i, hi⟩ := by
  let ePin := Equiv.ofBijective (pinList u e) hu
  let x := ePin.symm (i, j)
  have hxpin : pinList u e x = (i, j) := ePin.apply_symm_apply (i, j)
  have hxf : f (pinList u e x).1 = true := by
    rw [hxpin]
    exact hi
  apply Subtype.ext
  change ((pinsEnds f hf he (edgeOf x)).1 : I) = i
  rw [pinsEnds_fst_val, leftPin_edgeOf he x hxf, hxpin]

/-- For a vertex on the `false` side, `pinsPin hu i j` has right end `some i`. -/
theorem pinsEnds_pin_false {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    {i : I} (hi : f i = false) (j : Fin 4) :
    (pinsEnds f hf he (pinsPin hu i j)).2 = some ⟨i, hi⟩ := by
  let ePin := Equiv.ofBijective (pinList u e) hu
  let x := ePin.symm (i, j)
  have hxpin : pinList u e x = (i, j) := ePin.apply_symm_apply (i, j)
  have hxf : f (pinList u e x).1 = false := by
    rw [hxpin]
    exact hi
  obtain ⟨b, hbEdge, hbRight⟩ := rightPin_edgeOf hf he x hxf
  change (pinsEnds f hf he (edgeOf x)).2 = some ⟨i, hi⟩
  rw [hbEdge]
  refine congrArg some (Subtype.ext ?_)
  change (pinList u e (rightPin e f b)).1 = i
  rw [hbRight, hxpin]

/-- The pin map is injective on `Fin 4` at each vertex `i`. -/
theorem pinsPin_injective {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (i : I) :
    Function.Injective (pinsPin hu i) := by
  let ePin := Equiv.ofBijective (pinList u e) hu
  intro p₁ p₂ h
  let x₁ := ePin.symm (i, p₁)
  let x₂ := ePin.symm (i, p₂)
  have hx₁ : pinList u e x₁ = (i, p₁) := ePin.apply_symm_apply (i, p₁)
  have hx₂ : pinList u e x₂ = (i, p₂) := ePin.apply_symm_apply (i, p₂)
  have hxEq : x₁ = x₂ := by
    cases hi : f i with
    | true =>
      have hxf₁ : f (pinList u e x₁).1 = true := by rw [hx₁]; exact hi
      have hxf₂ : f (pinList u e x₂).1 = true := by rw [hx₂]; exact hi
      rw [← leftPin_edgeOf he x₁ hxf₁, ← leftPin_edgeOf he x₂ hxf₂]
      exact congrArg (leftPin e f) h
    | false =>
      have hxf₁ : f (pinList u e x₁).1 = false := by rw [hx₁]; exact hi
      have hxf₂ : f (pinList u e x₂).1 = false := by rw [hx₂]; exact hi
      obtain ⟨b₁, hb₁Edge, hb₁Right⟩ := rightPin_edgeOf hf he x₁ hxf₁
      obtain ⟨b₂, hb₂Edge, hb₂Right⟩ := rightPin_edgeOf hf he x₂ hxf₂
      have hbEq : b₁ = b₂ := Sum.inr.inj (hb₁Edge.symm.trans (h.trans hb₂Edge))
      rw [← hb₁Right, ← hb₂Right, hbEq]
  have hpair : (i, p₁) = (i, p₂) := by rw [← hx₁, ← hx₂, hxEq]
  exact (Prod.mk.inj hpair).2

/-- Each edge with left end `x` is the value of `pinsPin hu x.1` at some port. -/
theorem pinsEnds_left_exists {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    {x : { i : I // f i = true }} {d : Fin 4 ⊕ B} (hd : (pinsEnds f hf he d).1 = x) :
    ∃ j : Fin 4, pinsPin hu x.1 j = d := by
  let ePin := Equiv.ofBijective (pinList u e) hu
  let p : Fin 4 := (pinList u e (leftPin e f d)).2
  refine ⟨p, ?_⟩
  have hfst : (pinList u e (leftPin e f d)).1 = x.1 := by
    rw [← pinsEnds_fst_val f hf he d, hd]
  have hpair : pinList u e (leftPin e f d) = (x.1, p) := Prod.ext hfst rfl
  have hsymm : ePin.symm (x.1, p) = leftPin e f d := by
    rw [← hpair]
    exact ePin.symm_apply_apply (leftPin e f d)
  change edgeOf (ePin.symm (x.1, p)) = d
  rw [hsymm, edgeOf_leftPin]

/-- Each edge with right end `some y` is the value of `pinsPin hu y.1` at some port. -/
theorem pinsEnds_right_some_exists {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    {y : { i : I // f i = false }} {d : Fin 4 ⊕ B} (hd : (pinsEnds f hf he d).2 = some y) :
    ∃ j : Fin 4, pinsPin hu y.1 j = d := by
  let ePin := Equiv.ofBijective (pinList u e) hu
  cases d with
  | inl j => simp [pinsEnds] at hd
  | inr b =>
    have hbi : (pinList u e (rightPin e f b)).1 = y.1 := by
      have hsub :
          (⟨(pinList u e (rightPin e f b)).1, rightPin_false he b⟩ :
            { i : I // f i = false }) = y :=
        Option.some.inj hd
      exact congrArg Subtype.val hsub
    let p : Fin 4 := (pinList u e (rightPin e f b)).2
    refine ⟨p, ?_⟩
    have hpair : pinList u e (rightPin e f b) = (y.1, p) := Prod.ext hbi rfl
    have hsymm : ePin.symm (y.1, p) = rightPin e f b := by
      rw [← hpair]
      exact ePin.symm_apply_apply (rightPin e f b)
    change edgeOf (ePin.symm (y.1, p)) = .inr b
    rw [hsymm, edgeOf_rightPin]

/-- Each edge with right end `none` is a root edge `.inl j`. -/
theorem pinsEnds_right_none_exists {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    {d : Fin 4 ⊕ B} (hd : (pinsEnds f hf he d).2 = none) :
    ∃ j : Fin 4, d = .inl j := by
  cases d with
  | inl j => exact ⟨j, rfl⟩
  | inr b => simp [pinsEnds] at hd

/-- Count ports of a `true`-side vertex where `P` holds. -/
theorem pinsPin_pred_card_true {I B : Type} [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (P : Fin 4 ⊕ B → Prop) [DecidablePred P]
    (x : { i : I // f i = true }) :
    (univ.filter fun j : Fin 4 => P (pinsPin hu x.1 j)).card =
      (univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).1 = x ∧ P d).card := by
  refine Finset.card_bij (fun j _ => pinsPin hu x.1 j) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, pinsEnds_pin_true hu f hf he x.2 j, (mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h
    exact pinsPin_injective hu f hf he x.1 h
  · intro d hd
    obtain ⟨hx, hP⟩ := (mem_filter.mp hd).2
    obtain ⟨j, rfl⟩ := pinsEnds_left_exists hu f hf he hx
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hP⟩, rfl⟩

/-- Count ports of a `false`-side vertex where `P` holds. -/
theorem pinsPin_pred_card_false {I B : Type} [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (P : Fin 4 ⊕ B → Prop) [DecidablePred P]
    (y : { i : I // f i = false }) :
    (univ.filter fun j : Fin 4 => P (pinsPin hu y.1 j)).card =
      (univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).2 = some y ∧ P d).card := by
  refine Finset.card_bij (fun j _ => pinsPin hu y.1 j) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, pinsEnds_pin_false hu f hf he y.2 j, (mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h
    exact pinsPin_injective hu f hf he y.1 h
  · intro d hd
    obtain ⟨hy, hP⟩ := (mem_filter.mp hd).2
    obtain ⟨j, rfl⟩ := pinsEnds_right_some_exists hu f hf he hy
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hP⟩, rfl⟩

/-- Count root edges where `P` holds. -/
theorem pinsRoot_pred_card {I B : Type} [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (P : Fin 4 ⊕ B → Prop) [DecidablePred P] :
    (univ.filter fun j : Fin 4 => P (.inl j)).card =
      (univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).2 = none ∧ P d).card := by
  refine Finset.card_bij (fun j _ => (Sum.inl j : Fin 4 ⊕ B)) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h
    exact Sum.inl.inj h
  · intro d hd
    obtain ⟨hn, hP⟩ := (mem_filter.mp hd).2
    obtain ⟨j, rfl⟩ := pinsEnds_right_none_exists f hf he hn
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hP⟩, rfl⟩

/-- The port count in `S` at a `true`-side vertex is equal to its fiber count in `S`. -/
theorem pinsPin_mem_filter_card_true {I B : Type} [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (S : Finset (Fin 4 ⊕ B)) (x : { i : I // f i = true }) :
    (univ.filter fun j : Fin 4 => pinsPin hu x.1 j ∈ S).card =
      (S.filter fun d => (pinsEnds f hf he d).1 = x).card := by
  rw [pinsPin_pred_card_true hu f hf he (fun d => d ∈ S) x]
  congr 1
  ext d
  simp [and_comm]

/-- The port count in `S` at a `false`-side vertex is equal to its fiber count in `S`. -/
theorem pinsPin_mem_filter_card_false {I B : Type} [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (S : Finset (Fin 4 ⊕ B)) (y : { i : I // f i = false }) :
    (univ.filter fun j : Fin 4 => pinsPin hu y.1 j ∈ S).card =
      (S.filter fun d => (pinsEnds f hf he d).2 = some y).card := by
  rw [pinsPin_pred_card_false hu f hf he (fun d => d ∈ S) y]
  congr 1
  ext d
  simp [and_comm]

/-- The root port count in `S` is equal to the fiber count of `none` in `S`. -/
theorem pinsRoot_mem_filter_card {I B : Type} [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (S : Finset (Fin 4 ⊕ B)) :
    (univ.filter fun j : Fin 4 => (Sum.inl j : Fin 4 ⊕ B) ∈ S).card =
      (S.filter fun d => (pinsEnds f hf he d).2 = none).card := by
  rw [pinsRoot_pred_card f hf he (fun d => d ∈ S)]
  congr 1
  ext d
  simp [and_comm]

/-- The sum of `w` on the four ports of `x` is equal to its fiber sum. -/
theorem sum_pinsPin_true {I B α : Type} [Fintype B] [DecidableEq I] [AddCommMonoid α]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (w : Fin 4 ⊕ B → α) (x : { i : I // f i = true }) :
    (∑ j : Fin 4, w (pinsPin hu x.1 j)) =
      ∑ d ∈ univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).1 = x, w d := by
  refine Finset.sum_bij (fun j _ => pinsPin hu x.1 j) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _, pinsEnds_pin_true hu f hf he x.2 j⟩
  · intro j₁ _ j₂ _ h
    exact pinsPin_injective hu f hf he x.1 h
  · intro d hd
    obtain ⟨j, rfl⟩ := pinsEnds_left_exists hu f hf he (mem_filter.mp hd).2
    exact ⟨j, mem_univ j, rfl⟩
  · intro _ _
    rfl

/-- The sum of `w` on the four ports of `y` is equal to its fiber sum. -/
theorem sum_pinsPin_false {I B α : Type} [Fintype B] [DecidableEq I] [AddCommMonoid α]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (w : Fin 4 ⊕ B → α) (y : { i : I // f i = false }) :
    (∑ j : Fin 4, w (pinsPin hu y.1 j)) =
      ∑ d ∈ univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).2 = some y, w d := by
  refine Finset.sum_bij (fun j _ => pinsPin hu y.1 j) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _, pinsEnds_pin_false hu f hf he y.2 j⟩
  · intro j₁ _ j₂ _ h
    exact pinsPin_injective hu f hf he y.1 h
  · intro d hd
    obtain ⟨j, rfl⟩ := pinsEnds_right_some_exists hu f hf he (mem_filter.mp hd).2
    exact ⟨j, mem_univ j, rfl⟩
  · intro _ _
    rfl

/-- The sum of `w` on the four root edges is equal to the fiber sum at `none`. -/
theorem sum_pinsRoot {I B α : Type} [Fintype B] [DecidableEq I] [AddCommMonoid α]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (w : Fin 4 ⊕ B → α) :
    (∑ j : Fin 4, w (.inl j)) =
      ∑ d ∈ univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).2 = none, w d := by
  refine Finset.sum_bij (fun j _ => (Sum.inl j : Fin 4 ⊕ B)) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · intro j₁ _ j₂ _ h
    exact Sum.inl.inj h
  · intro d hd
    obtain ⟨j, rfl⟩ := pinsEnds_right_none_exists f hf he (mem_filter.mp hd).2
    exact ⟨j, mem_univ j, rfl⟩
  · intro _ _
    rfl

/-- Each vertex on the `true` side has degree four. -/
theorem pinsEnds_card_left {I B : Type} [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (x : { i : I // f i = true }) :
    (univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).1 = x).card = 4 := by
  have h := pinsPin_pred_card_true hu f hf he (fun _ => True) x
  simpa using h.symm

/-- Each vertex on the right side, and also `none`, has degree four. -/
theorem pinsEnds_card_right {I B : Type} [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (y : Option { i : I // f i = false }) :
    (univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).2 = y).card = 4 := by
  cases y with
  | none =>
    have h := pinsRoot_pred_card f hf he (fun _ => True)
    simpa using h.symm
  | some y =>
    have h := pinsPin_pred_card_false hu f hf he (fun _ => True) y
    simpa using h.symm

private def restrictColor {I : Type} (f : I → Bool)
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool) (i : I) : Bool :=
  if h : f i = true then g (.inl ⟨i, h⟩)
  else g (.inr (some ⟨i, Bool.eq_false_iff.mpr h⟩))

private theorem restrictColor_true {I : Type} (f : I → Bool)
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool)
    (x : { i : I // f i = true }) :
    restrictColor f g x.1 = g (.inl x) := by
  simp [restrictColor, x.2]

private theorem restrictColor_false {I : Type} (f : I → Bool)
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool)
    (y : { i : I // f i = false }) :
    restrictColor f g y.1 = g (.inr (some y)) := by
  have hne : f y.1 ≠ true := by
    rw [y.2]
    decide
  simp [restrictColor, hne]

private theorem cut_card_eq_outlet {I B : Type} [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool)
    (hroot : g (.inr none) = false) :
    (univ.filter fun d : Fin 4 ⊕ B =>
      g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)).card =
      outlet (lower e) (Prod.fst ∘ u) (restrictColor f g) := by
  rw [card_filter, Fintype.sum_sum_type]
  unfold outlet crossing
  rw [add_comm]
  congr 1
  · apply sum_congr rfl
    intro b _
    obtain ⟨y, hy, hpair⟩ := pinsEnds_inr_eq f hf he b
    rw [hy, ← restrictColor_true f g (pinsEnds f hf he (.inr b)).1, ← restrictColor_false f g y]
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [lower, h1, h2]
    · simp only [lower, h1, h2, ne_comm]
  · apply sum_congr rfl
    intro j _
    change (if g (.inl ⟨(u j).1, hf j⟩) ≠ g (.inr none) then 1 else 0) =
      (restrictColor f g (u j).1).toNat
    rw [hroot, ← restrictColor_true f g ⟨(u j).1, hf j⟩]
    cases restrictColor f g (u j).1 <;> rfl

private theorem pinsEnds_cut_of_root_false {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool)
    (hg : ∃ v w, g v ≠ g w) (hroot : g (.inr none) = false) :
    4 ≤ (univ.filter fun d : Fin 4 ⊕ B =>
      g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)).card := by
  let z : I → Bool := restrictColor f g
  have hzL (x : { i : I // f i = true }) : z x.1 = g (.inl x) := restrictColor_true f g x
  have hzR (y : { i : I // f i = false }) : z y.1 = g (.inr (some y)) := restrictColor_false f g y
  let T : Finset I := univ.filter fun i => z i = true
  let F : Finset I := univ.filter fun i => z i = false
  have hTne : T.Nonempty := by
    have htrue : ∃ v, g v = true := by
      obtain ⟨v, w, hvw⟩ := hg
      cases hv : g v <;> cases hw : g w
      · exact (hvw (hv.trans hw.symm)).elim
      · exact ⟨w, hw⟩
      · exact ⟨v, hv⟩
      · exact ⟨v, hv⟩
    obtain ⟨v, hv⟩ := htrue
    rcases v with x | (_ | y)
    · exact ⟨x.1, mem_filter.mpr ⟨mem_univ _, (hzL x).trans hv⟩⟩
    · rw [hroot] at hv
      exact Bool.noConfusion hv
    · exact ⟨y.1, mem_filter.mpr ⟨mem_univ _, (hzR y).trans hv⟩⟩
  have hTpos : 1 ≤ T.card := card_pos.mpr hTne
  by_cases hFne : F.Nonempty
  · have hFpos : 1 ≤ F.card := card_pos.mpr hFne
    by_cases hT2 : 2 ≤ T.card
    · obtain ⟨i₁, hi₁⟩ := hTne
      obtain ⟨i₂, hi₂⟩ := hFne
      have hnc : PathSubtour.Nonconstant z := by
        refine ⟨i₁, i₂, ?_⟩
        rw [(mem_filter.mp hi₁).2, (mem_filter.mp hi₂).2]
        decide
      rw [cut_card_eq_outlet f hf he g hroot]
      rcases hd z hnc with h12 | hltT | hltF
      · exact le_trans (by decide : 4 ≤ 12) h12
      · change 2 * T.card < outlet (lower e) (Prod.fst ∘ u) z at hltT
        change 4 ≤ outlet (lower e) (Prod.fst ∘ u) z
        omega
      · change 2 * (F.card + 1) < outlet (lower e) (Prod.fst ∘ u) z at hltF
        change 4 ≤ outlet (lower e) (Prod.fst ∘ u) z
        omega
    · have hT1 : T.card = 1 := by omega
      obtain ⟨i₀, hTeq⟩ := card_eq_one.mp hT1
      have hzIff (i : I) : z i = true ↔ i = i₀ := by
        have hmem : i ∈ T ↔ i = i₀ := by rw [hTeq, mem_singleton]
        simpa [T] using hmem
      cases hi₀ : f i₀ with
      | true =>
        let x₀ : { i : I // f i = true } := ⟨i₀, hi₀⟩
        have hrightFalse (y : Option { i : I // f i = false }) : g (.inr y) = false := by
          cases y with
          | none => exact hroot
          | some y =>
            have hne : y.1 ≠ i₀ := by
              intro h
              have hfy := y.2
              rw [h, hi₀] at hfy
              exact Bool.noConfusion hfy
            have hzt : z y.1 ≠ true := mt (hzIff y.1).mp hne
            rw [← hzR y]
            exact Bool.eq_false_iff.mpr hzt
        have hfilter :
            (univ.filter fun d : Fin 4 ⊕ B =>
              g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)) =
            univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).1 = x₀ := by
          ext d
          simp only [mem_filter, mem_univ, true_and, hrightFalse, ne_eq,
            Bool.not_eq_false, ← hzL]
          constructor
          · intro h
            exact Subtype.ext ((hzIff _).mp h)
          · intro h
            exact (hzIff _).mpr (congrArg Subtype.val h)
        rw [hfilter, pinsEnds_card_left hu f hf he x₀]
      | false =>
        let y₀ : { i : I // f i = false } := ⟨i₀, hi₀⟩
        have hleftFalse (x : { i : I // f i = true }) : g (.inl x) = false := by
          have hne : x.1 ≠ i₀ := by
            intro h
            have hfx := x.2
            rw [h, hi₀] at hfx
            exact Bool.noConfusion hfx
          have hzt : z x.1 ≠ true := mt (hzIff x.1).mp hne
          rw [← hzL x]
          exact Bool.eq_false_iff.mpr hzt
        have hrightIff (y : Option { i : I // f i = false }) :
            g (.inr y) = true ↔ y = some y₀ := by
          cases y with
          | none => simp [hroot]
          | some y =>
            rw [← hzR y, hzIff]
            constructor
            · intro h
              exact congrArg some (Subtype.ext h)
            · intro h
              exact congrArg Subtype.val (Option.some.inj h)
        have hfilter :
            (univ.filter fun d : Fin 4 ⊕ B =>
              g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)) =
            univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).2 = some y₀ := by
          ext d
          simp only [mem_filter, mem_univ, true_and, hleftFalse, ne_eq]
          rw [← hrightIff]
          cases g (.inr (pinsEnds f hf he d).2) <;> decide
        rw [hfilter, pinsEnds_card_right hu f hf he (some y₀)]
  · have hallTrue (i : I) : z i = true := by
      cases hzi : z i with
      | true => rfl
      | false =>
        exact (hFne ⟨i, mem_filter.mpr ⟨mem_univ i, hzi⟩⟩).elim
    have hfilter :
        (univ.filter fun d : Fin 4 ⊕ B =>
          g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)) =
        univ.filter fun d : Fin 4 ⊕ B => (pinsEnds f hf he d).2 = none := by
      ext d
      simp only [mem_filter, mem_univ, true_and, ← hzL, hallTrue]
      cases hy : (pinsEnds f hf he d).2 with
      | none => simp [hroot]
      | some y => simp [← hzR y, hallTrue]
    rw [hfilter, pinsEnds_card_right hu f hf he none]

/-- Each nonconstant cut of the bipartite multigraph has a minimum of four edges. -/
theorem pinsEnds_cut {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u)) :
    ∀ g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool,
      (∃ v w, g v ≠ g w) →
      4 ≤ (univ.filter fun d : Fin 4 ⊕ B =>
        g (.inl (pinsEnds f hf he d).1) ≠ g (.inr (pinsEnds f hf he d).2)).card := by
  intro g hg
  cases hroot : g (.inr none) with
  | false => exact pinsEnds_cut_of_root_false hu f hf he hd g hg hroot
  | true =>
    let g' : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool := fun v => !g v
    have hg' : ∃ v w, g' v ≠ g' w := by
      obtain ⟨v, w, hvw⟩ := hg
      refine ⟨v, w, ?_⟩
      dsimp only [g']
      cases hv : g v <;> cases hw : g w <;> simp_all
    have hroot' : g' (.inr none) = false := by simp [g', hroot]
    have hbound := pinsEnds_cut_of_root_false hu f hf he hd g' hg' hroot'
    convert hbound using 2
    ext d
    simp only [mem_filter, mem_univ, true_and, g']
    cases g (.inl (pinsEnds f hf he d).1) <;> cases g (.inr (pinsEnds f hf he d).2) <;> decide

/-- Each bipartite pin system that obeys `LongCuts` gives a 4-regular bipartite
multigraph with minimum cut four and an injective pin map. -/
theorem exists_bipartite_pins_graph {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u)) :
    ∃ (ends : Fin 4 ⊕ B → { i : I // f i = true } × Option { i : I // f i = false })
      (pin : I → Fin 4 → Fin 4 ⊕ B),
      (∀ x : { i : I // f i = true }, (univ.filter fun d => (ends d).1 = x).card = 4) ∧
      (∀ y : Option { i : I // f i = false }, (univ.filter fun d => (ends d).2 = y).card = 4) ∧
      (∀ g : { i : I // f i = true } ⊕ Option { i : I // f i = false } → Bool,
        (∃ v w, g v ≠ g w) →
        4 ≤ (univ.filter fun d => g (.inl (ends d).1) ≠ g (.inr (ends d).2)).card) ∧
      (∀ i : I, Function.Injective (pin i)) ∧
      (∀ j : Fin 4, pin (u j).1 (u j).2 = .inl j) ∧
      (∀ b : B, pin (e b).1.1 (e b).1.2 = .inr b ∧ pin (e b).2.1 (e b).2.2 = .inr b) ∧
      (∀ j : Fin 4, (ends (.inl j)).1 = ⟨(u j).1, hf j⟩ ∧ (ends (.inl j)).2 = none) ∧
      (∀ (i : I) (hi : f i = true) (j : Fin 4), (ends (pin i j)).1 = ⟨i, hi⟩) ∧
      (∀ (i : I) (hi : f i = false) (j : Fin 4), (ends (pin i j)).2 = some ⟨i, hi⟩) :=
  ⟨pinsEnds f hf he, pinsPin hu,
    pinsEnds_card_left hu f hf he,
    pinsEnds_card_right hu f hf he,
    pinsEnds_cut hu f hf he hd,
    pinsPin_injective hu f hf he,
    pinsPin_root hu,
    fun b => ⟨pinsPin_edge_fst hu b, pinsPin_edge_snd hu b⟩,
    fun j => ⟨pinsEnds_inl_fst f hf he j, pinsEnds_inl_snd f hf he j⟩,
    fun _ hi j => pinsEnds_pin_true hu f hf he hi j,
    fun _ hi j => pinsEnds_pin_false hu f hf he hi j⟩

/-- Make port permutations from a proper 4-edge coloring of `pinsEnds`. -/
theorem port_perms_of_edge_coloring {I B : Type}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (c : Fin 4 ⊕ B → Fin 4)
    (hcL : ∀ x k, ∃! d, (pinsEnds f hf he d).1 = x ∧ c d = k)
    (hcR : ∀ y k, ∃! d, (pinsEnds f hf he d).2 = y ∧ c d = k) :
    ∃ κ : I → Equiv.Perm (Fin 4),
      (∀ j, κ (u j).1 (u j).2 = j) ∧ (∀ b, κ (e b).1.1 (e b).1.2 = κ (e b).2.1 (e b).2.2) := by
  have hσInj : Function.Injective (fun k : Fin 4 => c (.inl k)) := by
    intro k₁ k₂ h
    obtain ⟨d, _, huniq⟩ := hcR none (c (.inl k₁))
    have h1 : Sum.inl k₁ = d := huniq (.inl k₁) ⟨rfl, rfl⟩
    have h2 : Sum.inl k₂ = d := huniq (.inl k₂) ⟨rfl, h.symm⟩
    exact Sum.inl.inj (h1.trans h2.symm)
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (fun k : Fin 4 => c (.inl k))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσInj, rfl⟩)
  let c' : Fin 4 ⊕ B → Fin 4 := fun d => σ.symm (c d)
  have hκInj (i : I) : Function.Injective (fun p : Fin 4 => c' (pinsPin hu i p)) := by
    intro p₁ p₂ h
    have hcEq : c (pinsPin hu i p₁) = c (pinsPin hu i p₂) := σ.symm.injective h
    cases hi : f i with
    | true =>
      let iL : { i : I // f i = true } := ⟨i, hi⟩
      obtain ⟨d, _, huniq⟩ := hcL iL (c (pinsPin hu i p₁))
      have h1 : pinsPin hu i p₁ = d := huniq _ ⟨pinsEnds_pin_true hu f hf he hi p₁, rfl⟩
      have h2 : pinsPin hu i p₂ = d := huniq _ ⟨pinsEnds_pin_true hu f hf he hi p₂, hcEq.symm⟩
      exact pinsPin_injective hu f hf he i (h1.trans h2.symm)
    | false =>
      let iR : { i : I // f i = false } := ⟨i, hi⟩
      obtain ⟨d, _, huniq⟩ := hcR (some iR) (c (pinsPin hu i p₁))
      have h1 : pinsPin hu i p₁ = d := huniq _ ⟨pinsEnds_pin_false hu f hf he hi p₁, rfl⟩
      have h2 : pinsPin hu i p₂ = d := huniq _ ⟨pinsEnds_pin_false hu f hf he hi p₂, hcEq.symm⟩
      exact pinsPin_injective hu f hf he i (h1.trans h2.symm)
  let κ : I → Equiv.Perm (Fin 4) := fun i =>
    Equiv.ofBijective (fun p : Fin 4 => c' (pinsPin hu i p))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hκInj i, rfl⟩)
  refine ⟨κ, ?_, ?_⟩
  · intro j
    change σ.symm (c (pinsPin hu (u j).1 (u j).2)) = j
    rw [pinsPin_root hu j]
    exact σ.symm_apply_apply j
  · intro b
    change c' (pinsPin hu (e b).1.1 (e b).1.2) = c' (pinsPin hu (e b).2.1 (e b).2.2)
    rw [pinsPin_edge_fst hu b, pinsPin_edge_snd hu b]

/-- Give the port coloring result of `BipartitePins` from the multigraph reduction. -/
theorem bipartite_colors {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (f : I → Bool)
    (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1) :
    ∃ κ : I → Equiv.Perm (Fin 4),
      (∀ j, κ (u j).1 (u j).2 = j) ∧ (∀ b, κ (e b).1.1 (e b).1.2 = κ (e b).2.1 (e b).2.2) := by
  obtain ⟨c, hcL, hcR⟩ :=
    regular_coloring 4
      (fun d => (pinsEnds f hf he d).1)
      (fun d => (pinsEnds f hf he d).2)
      (pinsEnds_card_left hu f hf he)
      (pinsEnds_card_right hu f hf he)
  exact port_perms_of_edge_coloring hu f hf he c hcL hcR

#print axioms pinsEnds_card_left
#print axioms pinsEnds_card_right
#print axioms pinsEnds_cut
#print axioms exists_bipartite_pins_graph
#print axioms port_perms_of_edge_coloring
#print axioms bipartite_colors

end

end CutParityLaw
