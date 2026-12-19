import RegularMatching
import PinIncidence

/-!
# Port colorings of bipartite pin systems

Each bipartite pin system with four external pins gives a 4-regular bipartite multigraph.
An edge coloring of this multigraph gives a port permutation at each vertex.
-/

namespace CutParityLaw

open Finset

noncomputable section

/-- The port permutations agree with the external pins.
Each internal edge has the same color at its two ends. -/
theorem bipartite_colors {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (f : I → Bool)
    (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1) :
    ∃ κ : I → Equiv.Perm (Fin 4),
      (∀ j, κ (u j).1 (u j).2 = j) ∧ (∀ b, κ (e b).1.1 (e b).1.2 = κ (e b).2.1 (e b).2.2) := by
  let E := Fin 4 ⊕ B
  let L := { i : I // f i = true }
  let R := Option { i : I // f i = false }
  let ePin : (Fin 4 ⊕ B × Bool) ≃ I × Fin 4 := Equiv.ofBijective (pinList u e) hu
  let edgeOf : Fin 4 ⊕ B × Bool → E
    | .inl j => .inl j
    | .inr (b, _) => .inr b
  let leftPin : E → Fin 4 ⊕ B × Bool
    | .inl j => .inl j
    | .inr b => if f (e b).1.1 then .inr (b, false) else .inr (b, true)
  let rightPin (b : B) : Fin 4 ⊕ B × Bool :=
    if f (e b).1.1 then .inr (b, true) else .inr (b, false)
  have hleftTrue (x : E) : f (pinList u e (leftPin x)).1 = true := by
    cases x with
    | inl j => exact hf j
    | inr b =>
      have hne := he b
      cases h1 : f (e b).1.1 <;> cases h2 : f (e b).2.1 <;>
        simp [leftPin, pinList, h1, h2] at hne ⊢
  have hrightFalse (b : B) : f (pinList u e (rightPin b)).1 = false := by
    have hne := he b
    cases h1 : f (e b).1.1 <;> cases h2 : f (e b).2.1 <;>
      simp [rightPin, pinList, h1, h2] at hne ⊢
  have hedgeLeft (x : E) : edgeOf (leftPin x) = x := by
    cases x with
    | inl j => rfl
    | inr b => cases h : f (e b).1.1 <;> simp [edgeOf, leftPin, h]
  have hedgeRight (b : B) : edgeOf (rightPin b) = .inr b := by
    cases h : f (e b).1.1 <;> simp [edgeOf, rightPin, h]
  have hleftEdgeOf (x : Fin 4 ⊕ B × Bool) (hx : f (pinList u e x).1 = true) :
      leftPin (edgeOf x) = x := by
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
  have hrightEdgeOf (x : Fin 4 ⊕ B × Bool) (hx : f (pinList u e x).1 = false) :
      ∃ b, edgeOf x = .inr b ∧ rightPin b = x := by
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
  let l : E → L := fun x => ⟨(pinList u e (leftPin x)).1, hleftTrue x⟩
  let r : E → R
    | .inl _ => none
    | .inr b => some ⟨(pinList u e (rightPin b)).1, hrightFalse b⟩
  let pinEdge (i : I) (p : Fin 4) : E := edgeOf (ePin.symm (i, p))
  have hpinL (i : L) (p : Fin 4) : l (pinEdge i.1 p) = i := by
    let x := ePin.symm (i.1, p)
    have hxpin : pinList u e x = (i.1, p) := ePin.apply_symm_apply (i.1, p)
    have hxf : f (pinList u e x).1 = true := by
      rw [hxpin]
      exact i.2
    apply Subtype.ext
    change (pinList u e (leftPin (edgeOf x))).1 = i.1
    rw [hleftEdgeOf x hxf, hxpin]
  have hpinL_inj (i : L) : Function.Injective (pinEdge i.1) := by
    intro p₁ p₂ h
    let x₁ := ePin.symm (i.1, p₁)
    let x₂ := ePin.symm (i.1, p₂)
    have hx₁ : pinList u e x₁ = (i.1, p₁) := ePin.apply_symm_apply (i.1, p₁)
    have hx₂ : pinList u e x₂ = (i.1, p₂) := ePin.apply_symm_apply (i.1, p₂)
    have hxf₁ : f (pinList u e x₁).1 = true := by
      rw [hx₁]
      exact i.2
    have hxf₂ : f (pinList u e x₂).1 = true := by
      rw [hx₂]
      exact i.2
    have hxEq : x₁ = x₂ := by
      rw [← hleftEdgeOf x₁ hxf₁, ← hleftEdgeOf x₂ hxf₂]
      exact congrArg leftPin h
    have hpair : (i.1, p₁) = (i.1, p₂) := by
      rw [← hx₁, ← hx₂, hxEq]
    exact (Prod.mk.inj hpair).2
  have hpinR (i : { i : I // f i = false }) (p : Fin 4) : r (pinEdge i.1 p) = some i := by
    let x := ePin.symm (i.1, p)
    have hxpin : pinList u e x = (i.1, p) := ePin.apply_symm_apply (i.1, p)
    have hxf : f (pinList u e x).1 = false := by
      rw [hxpin]
      exact i.2
    obtain ⟨b, hbEdge, hbRight⟩ := hrightEdgeOf x hxf
    change r (edgeOf x) = some i
    rw [hbEdge]
    refine congrArg some (Subtype.ext ?_)
    change (pinList u e (rightPin b)).1 = i.1
    rw [hbRight, hxpin]
  have hpinR_inj (i : { i : I // f i = false }) : Function.Injective (pinEdge i.1) := by
    intro p₁ p₂ h
    let x₁ := ePin.symm (i.1, p₁)
    let x₂ := ePin.symm (i.1, p₂)
    have hx₁ : pinList u e x₁ = (i.1, p₁) := ePin.apply_symm_apply (i.1, p₁)
    have hx₂ : pinList u e x₂ = (i.1, p₂) := ePin.apply_symm_apply (i.1, p₂)
    have hxf₁ : f (pinList u e x₁).1 = false := by
      rw [hx₁]
      exact i.2
    have hxf₂ : f (pinList u e x₂).1 = false := by
      rw [hx₂]
      exact i.2
    obtain ⟨b₁, hb₁Edge, hb₁Right⟩ := hrightEdgeOf x₁ hxf₁
    obtain ⟨b₂, hb₂Edge, hb₂Right⟩ := hrightEdgeOf x₂ hxf₂
    have hbEq : b₁ = b₂ := Sum.inr.inj (hb₁Edge.symm.trans (h.trans hb₂Edge))
    have hxEq : x₁ = x₂ := by
      rw [← hb₁Right, ← hb₂Right, hbEq]
    have hpair : (i.1, p₁) = (i.1, p₂) := by
      rw [← hx₁, ← hx₂, hxEq]
    exact (Prod.mk.inj hpair).2
  have hl (i : L) : (univ.filter fun x : E => l x = i).card = 4 := by
    have hbij : (univ : Finset (Fin 4)).card = (univ.filter fun x : E => l x = i).card := by
      refine Finset.card_bij (fun p _ => pinEdge i.1 p) ?_ ?_ ?_
      · intro p _
        exact mem_filter.mpr ⟨mem_univ _, hpinL i p⟩
      · intro p₁ _ p₂ _ h
        exact hpinL_inj i h
      · intro x hx
        have hlx : l x = i := (mem_filter.mp hx).2
        let p : Fin 4 := (pinList u e (leftPin x)).2
        refine ⟨p, mem_univ p, ?_⟩
        have hpair : pinList u e (leftPin x) = (i.1, p) :=
          Prod.ext (congrArg Subtype.val hlx) rfl
        have hsymm : ePin.symm (i.1, p) = leftPin x := by
          rw [← hpair]
          exact ePin.symm_apply_apply (leftPin x)
        change edgeOf (ePin.symm (i.1, p)) = x
        rw [hsymm, hedgeLeft x]
    rw [← hbij]
    simp
  have hr (j : R) : (univ.filter fun x : E => r x = j).card = 4 := by
    cases j with
    | none =>
      have hbij : (univ : Finset (Fin 4)).card = (univ.filter fun x : E => r x = none).card := by
        refine Finset.card_bij (fun k _ => (Sum.inl k : E)) ?_ ?_ ?_
        · intro k _
          exact mem_filter.mpr ⟨mem_univ _, rfl⟩
        · intro k₁ _ k₂ _ h
          exact Sum.inl.inj h
        · intro x hx
          have hrx : r x = none := (mem_filter.mp hx).2
          cases x with
          | inl k => exact ⟨k, mem_univ k, rfl⟩
          | inr b => simp [r] at hrx
      rw [← hbij]
      simp
    | some i =>
      have hbij : (univ : Finset (Fin 4)).card = (univ.filter fun x : E => r x = some i).card := by
        refine Finset.card_bij (fun p _ => pinEdge i.1 p) ?_ ?_ ?_
        · intro p _
          exact mem_filter.mpr ⟨mem_univ _, hpinR i p⟩
        · intro p₁ _ p₂ _ h
          exact hpinR_inj i h
        · intro x hx
          have hrx : r x = some i := (mem_filter.mp hx).2
          cases x with
          | inl k => simp [r] at hrx
          | inr b =>
            have hbi : (pinList u e (rightPin b)).1 = i.1 := by
              have hsub :
                  (⟨(pinList u e (rightPin b)).1, hrightFalse b⟩ : { i : I // f i = false }) = i :=
                Option.some.inj hrx
              exact congrArg Subtype.val hsub
            let p : Fin 4 := (pinList u e (rightPin b)).2
            refine ⟨p, mem_univ p, ?_⟩
            have hpair : pinList u e (rightPin b) = (i.1, p) := Prod.ext hbi rfl
            have hsymm : ePin.symm (i.1, p) = rightPin b := by
              rw [← hpair]
              exact ePin.symm_apply_apply (rightPin b)
            change edgeOf (ePin.symm (i.1, p)) = Sum.inr b
            rw [hsymm, hedgeRight b]
      rw [← hbij]
      simp
  obtain ⟨c, hcL, hcR⟩ := regular_coloring 4 l r hl hr
  have hσInj : Function.Injective (fun k : Fin 4 => c (.inl k)) := by
    intro k₁ k₂ h
    obtain ⟨x, _, huniq⟩ := hcR none (c (.inl k₁))
    have h1 : Sum.inl k₁ = x := huniq (.inl k₁) ⟨rfl, rfl⟩
    have h2 : Sum.inl k₂ = x := huniq (.inl k₂) ⟨rfl, h.symm⟩
    exact Sum.inl.inj (h1.trans h2.symm)
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (fun k : Fin 4 => c (.inl k))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσInj, rfl⟩)
  let c' : E → Fin 4 := fun x => σ.symm (c x)
  have hκInj (i : I) : Function.Injective (fun p : Fin 4 => c' (pinEdge i p)) := by
    intro p₁ p₂ h
    have hcEq : c (pinEdge i p₁) = c (pinEdge i p₂) := σ.symm.injective h
    cases hi : f i with
    | true =>
      let iL : L := ⟨i, hi⟩
      obtain ⟨x, _, huniq⟩ := hcL iL (c (pinEdge i p₁))
      have h1 : pinEdge i p₁ = x := huniq _ ⟨hpinL iL p₁, rfl⟩
      have h2 : pinEdge i p₂ = x := huniq _ ⟨hpinL iL p₂, hcEq.symm⟩
      exact hpinL_inj iL (h1.trans h2.symm)
    | false =>
      let iR : { i : I // f i = false } := ⟨i, hi⟩
      obtain ⟨x, _, huniq⟩ := hcR (some iR) (c (pinEdge i p₁))
      have h1 : pinEdge i p₁ = x := huniq _ ⟨hpinR iR p₁, rfl⟩
      have h2 : pinEdge i p₂ = x := huniq _ ⟨hpinR iR p₂, hcEq.symm⟩
      exact hpinR_inj iR (h1.trans h2.symm)
  let κ : I → Equiv.Perm (Fin 4) := fun i =>
    Equiv.ofBijective (fun p : Fin 4 => c' (pinEdge i p))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hκInj i, rfl⟩)
  refine ⟨κ, ?_, ?_⟩
  · intro j
    have hsymm : ePin.symm (u j) = .inl j := ePin.symm_apply_apply (.inl j)
    change σ.symm (c (edgeOf (ePin.symm ((u j).1, (u j).2)))) = j
    rw [Prod.mk.eta, hsymm]
    exact σ.symm_apply_apply j
  · intro b
    have h1 : ePin.symm (e b).1 = .inr (b, false) := ePin.symm_apply_apply (.inr (b, false))
    have h2 : ePin.symm (e b).2 = .inr (b, true) := ePin.symm_apply_apply (.inr (b, true))
    change c' (edgeOf (ePin.symm ((e b).1.1, (e b).1.2))) =
      c' (edgeOf (ePin.symm ((e b).2.1, (e b).2.2)))
    rw [Prod.mk.eta, Prod.mk.eta, h1, h2]

#print axioms bipartite_colors

end

end CutParityLaw
