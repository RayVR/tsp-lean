import ConditionalRows

/-!
The difference across a child is equal to its terminal flux.
Each row and child also satisfy three inequalities for cuts.
-/

namespace DirectedGap

variable {r : ℕ} {I E : Type} [DecidableEq I] {p : Fin r → Bool → I}

theorem contact (hp : Ports p) (neg : Bool) (d : E → Option Bool)
    (q : Index (Layer r I E)) (i : Fin r) (c : Bool) :
    let w := fun b j => cap neg ((pattern p d q).entry b j)
    let m := charge neg d (child p d q i)
    due neg d (child p d q i) = (w false (p i true) : ℤ) - w false (p i false) ∧
    quota neg ≤ w c (p i true) + m ∧
    quota neg ≤ w c (p i false) + m ∧
    2 * quota neg ≤ w c (p i true) + w c (p i false) + m := by
  have hne := hp.apart i
  dsimp only
  rcases q with (⟨b,j⟩ | ⟨j,e⟩) | ⟨t,f⟩
  · simp only [child,pattern,Pattern.entry,due,charge]
    by_cases hl : p i true = j
    · subst j
      rw [(face_iff hp i _ true).2 rfl]
      cases b <;> cases c <;> cases neg <;> simp [hne.symm,cap,boundary,quota]
    by_cases hr : p i false = j
    · subst j
      rw [(face_iff hp i _ false).2 rfl]
      cases b <;> cases c <;> cases neg <;> simp [hne,cap,boundary,quota]
    cases b <;> cases c <;> cases neg <;>
      simp [hl,hr,Ne.symm hl,Ne.symm hr,face,cap,boundary,quota]
  · cases h : d e with
    | none =>
      by_cases hij : j = i <;> cases neg <;>
        simp [child,h,hij,pattern,Pattern.entry,due,charge,cap,boundary,quota]
    | some b =>
      by_cases hij : j = i
      · subst j
        cases b <;> cases neg <;>
          simp [child,h,pattern,Pattern.entry,due,charge,cap,hne,hne.symm,quota]
      · simp only [child,hij,↓reduceIte,h,Option.bind,pattern,Pattern.entry,due,charge]
        by_cases hl : p i true = p j b
        · rw [(face_iff hp i _ true).2 hl,← hl]
          cases neg <;> simp [hne.symm,cap,boundary,quota]
        by_cases hr : p i false = p j b
        · rw [(face_iff hp i _ false).2 hr,← hr]
          cases neg <;> simp [hne,cap,boundary,quota]
        cases neg <;> simp [hl,hr,Ne.symm hl,Ne.symm hr,face,cap,boundary,quota]
  · cases t <;> cases neg <;> rcases f with _|b <;> cases c <;>
      simp only [child,pattern,Pattern.entry,due,charge] <;>
      first | decide | (cases b <;> decide)

#print axioms contact

end DirectedGap
