import TriangleWiring
import TriangleUniformPorts
import PinIncidence

/-!
# Port order after removal of a root label

The four open ports replace the four incidences of the removed rail label.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Child (r : I) := {i : I // i ≠ r}

abbrev Inner (R : Equiv.Perm (I × Bool)) (r : I) :=
  {p : I × Bool // p.1 ≠ r ∧ (R p).1 ≠ r}

private def otherDart (R : Equiv.Perm (I × Bool)) (r : I) : Fin 4 → I × Bool
  | 0 => R (r,false)
  | 1 => R (R (r,false))
  | 2 => R (r,true)
  | 3 => R (R (r,true))

private def otherPort (p : I × Bool) : Fin 4 → Fin 4
  | 0 => if p.2 then 3 else 1
  | 1 => if p.2 then 2 else 0
  | 2 => if p.2 then 3 else 1
  | 3 => if p.2 then 2 else 0

omit [Fintype I] [DecidableEq I] in
private theorem other_ne (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p) (j : Fin 4) :
    (otherDart R r j).1 ≠ r := by
  fin_cases j
  · exact (hR (r,false)).symm
  · intro h
    exact hR (R (R (r,false))) (h.trans (congrArg Prod.fst (htri (r,false))).symm)
  · exact (hR (r,true)).symm
  · intro h
    exact hR (R (R (r,true))) (h.trans (congrArg Prod.fst (htri (r,true))).symm)

/-- Internal darts between two labels other than the root. -/
def openWire (R : Equiv.Perm (I × Bool)) (r : I)
    (ρ : Child r → Equiv.Perm (Fin 4)) (p : Inner R r) :
    (Child r × Fin 4) × (Child r × Fin 4) :=
  ((⟨p.1.1,p.2.1⟩,ρ ⟨p.1.1,p.2.1⟩ (if p.1.2 then 2 else 0)),
    (⟨(R p.1).1,p.2.2⟩,ρ ⟨(R p.1).1,p.2.2⟩ (if (R p.1).2 then 3 else 1)))

/-- The child endpoint opposite each incidence of the removed rail label. -/
def openPorts (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (ρ : Child r → Equiv.Perm (Fin 4)) (j : Fin 4) : Child r × Fin 4 :=
  let p := otherDart R r j
  let i : Child r := ⟨p.1,other_ne R r hR htri j⟩
  (i,ρ i (otherPort p j))

omit [Fintype I] [DecidableEq I] in
private theorem incidence_in (R : Equiv.Perm (I × Bool)) (p : I × Bool) :
    incidence R p.1 (if p.2 then 3 else 1) = R (R p) := by
  rcases p with ⟨i,b⟩
  cases b <;> rfl

omit [Fintype I] [DecidableEq I] in
private theorem incidence_out (R : Equiv.Perm (I × Bool)) (p : I × Bool) :
    incidence R p.1 (if p.2 then 2 else 0) = p := by
  rcases p with ⟨i,b⟩
  cases b <;> rfl

omit [Fintype I] [DecidableEq I] in
/-- An open port names the same incidence as its removed-root port. -/
theorem open_incidence (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (ρ : Child r → Equiv.Perm (Fin 4)) (j : Fin 4) :
    let q := openPorts R r hR htri ρ j
    incidence R q.1.1 ((ρ q.1).symm q.2) = incidence R r j := by
  fin_cases j
  · simp only [openPorts,otherDart,otherPort,Equiv.symm_apply_apply,incidence_in]
    exact htri (r,false)
  · simp only [openPorts,otherDart,otherPort,Equiv.symm_apply_apply,incidence_out]
    rfl
  · simp only [openPorts,otherDart,otherPort,Equiv.symm_apply_apply,incidence_in]
    exact htri (r,true)
  · simp only [openPorts,otherDart,otherPort,Equiv.symm_apply_apply,incidence_out]
    rfl

private def openPreimage (R : Equiv.Perm (I × Bool)) (r : I)
    (htri : ∀ p, R (R (R p)) = p) (ρ : Child r → Equiv.Perm (Fin 4))
    (q : Child r × Fin 4) : Fin 4 ⊕ Inner R r × Bool :=
  match (ρ q.1).symm q.2 with
  | 0 =>
      let p : I × Bool := (q.1.1,false)
      if hr : (R p).1 = r then
        .inl (if (R p).2 then 3 else 1)
      else .inr (⟨p,q.1.2,hr⟩,false)
  | 1 =>
      let p := R (R (q.1.1,false))
      if hr : p.1 = r then
        .inl (if p.2 then 2 else 0)
      else .inr (⟨p,hr,by rw [htri]; exact q.1.2⟩,true)
  | 2 =>
      let p : I × Bool := (q.1.1,true)
      if hr : (R p).1 = r then
        .inl (if (R p).2 then 3 else 1)
      else .inr (⟨p,q.1.2,hr⟩,false)
  | 3 =>
      let p := R (R (q.1.1,true))
      if hr : p.1 = r then
        .inl (if p.2 then 2 else 0)
      else .inr (⟨p,hr,by rw [htri]; exact q.1.2⟩,true)

omit [Fintype I] in
/-- Removing one triangle leaves one use of each child port. -/
theorem open_bijective (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (ρ : Child r → Equiv.Perm (Fin 4)) :
    Function.Bijective (pinList (openPorts R r hR htri ρ) (openWire R r ρ)) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨openPreimage R r htri ρ,?_,?_⟩
  · rintro (j|⟨p,b⟩)
    · fin_cases j
      · cases hb : (R (r,false)).2
        · have he : ((R (r,false)).1,false) = R (r,false) := by ext <;> simp [hb]
          simp [openPreimage,pinList,openPorts,openWire,otherDart,otherPort,hR,hb,he,htri]
        · have he : ((R (r,false)).1,true) = R (r,false) := by ext <;> simp [hb]
          simp [openPreimage,pinList,openPorts,openWire,otherDart,otherPort,hR,hb,he,htri]
      · cases hb : (R (R (r,false))).2
        · have he : ((R (R (r,false))).1,false) = R (R (r,false)) := by ext <;> simp [hb]
          simp [openPreimage,pinList,openPorts,openWire,otherDart,otherPort,hR,hb,he,htri]
        · have he : ((R (R (r,false))).1,true) = R (R (r,false)) := by ext <;> simp [hb]
          simp [openPreimage,pinList,openPorts,openWire,otherDart,otherPort,hR,hb,he,htri]
      · cases hb : (R (r,true)).2
        · have he : ((R (r,true)).1,false) = R (r,true) := by ext <;> simp [hb]
          simp [openPreimage,pinList,openPorts,openWire,otherDart,otherPort,hR,hb,he,htri]
        · have he : ((R (r,true)).1,true) = R (r,true) := by ext <;> simp [hb]
          simp [openPreimage,pinList,openPorts,openWire,otherDart,otherPort,hR,hb,he,htri]
      · cases hb : (R (R (r,true))).2
        · have he : ((R (R (r,true))).1,false) = R (R (r,true)) := by ext <;> simp [hb]
          simp [openPreimage,pinList,openPorts,openWire,otherDart,otherPort,hR,hb,he,htri]
        · have he : ((R (R (r,true))).1,true) = R (R (r,true)) := by ext <;> simp [hb]
          simp [openPreimage,pinList,openPorts,openWire,otherDart,otherPort,hR,hb,he,htri]
    · rcases p with ⟨⟨i,s⟩,hi,hRi⟩
      cases b
      · cases s <;> simp [openPreimage,pinList,openWire,hi,hRi]
      · cases s
        · cases hb : (R (i,false)).2
          · have he : ((R (i,false)).1,false) = R (i,false) := by ext <;> simp [hb]
            simp [openPreimage,pinList,openWire,hi,hRi,hb,he,htri]
          · have he : ((R (i,false)).1,true) = R (i,false) := by ext <;> simp [hb]
            simp [openPreimage,pinList,openWire,hi,hRi,hb,he,htri]
        · cases hb : (R (i,true)).2
          · have he : ((R (i,true)).1,false) = R (i,true) := by ext <;> simp [hb]
            simp [openPreimage,pinList,openWire,hi,hRi,hb,he,htri]
          · have he : ((R (i,true)).1,true) = R (i,true) := by ext <;> simp [hb]
            simp [openPreimage,pinList,openWire,hi,hRi,hb,he,htri]
  · rintro ⟨i,j⟩
    generalize hjraw : (ρ i).symm j = s
    fin_cases s
    · let p : I × Bool := (i.1,false)
      have hj : ρ i 0 = j := by
        simpa only [hjraw] using Equiv.apply_symm_apply (ρ i) j
      by_cases hr : (R p).1 = r
      · cases hb : (R p).2
        · have he : R p = (r,false) := Prod.ext hr hb
          have back : R (R (r,false)) = p := by rw [← he]; exact htri p
          simp [openPreimage,hjraw,hr,pinList,openPorts,otherDart,otherPort,
            openWire,p,htri,hb,back,hj]
        · have he : R p = (r,true) := Prod.ext hr hb
          have back : R (R (r,true)) = p := by rw [← he]; exact htri p
          simp [openPreimage,hjraw,hr,pinList,openPorts,otherDart,otherPort,
            openWire,p,htri,hb,back,hj]
      · simp [openPreimage,hjraw,hr,pinList,openWire,p] at hj ⊢
        ext
        all_goals simp [hj]
    · let p := R (R (i.1,false))
      have hj : ρ i 1 = j := by
        simpa only [hjraw] using Equiv.apply_symm_apply (ρ i) j
      by_cases hr : p.1 = r
      · cases hb : p.2
        · have he : p = (r,false) := Prod.ext hr hb
          have back : R (r,false) = (i.1,false) := by rw [← he]; exact htri (i.1,false)
          simp [openPreimage,hjraw,hr,pinList,openPorts,otherDart,otherPort,
            openWire,p,htri,hb,back,hj]
        · have he : p = (r,true) := Prod.ext hr hb
          have back : R (r,true) = (i.1,false) := by rw [← he]; exact htri (i.1,false)
          simp [openPreimage,hjraw,hr,pinList,openPorts,otherDart,otherPort,
            openWire,p,htri,hb,back,hj]
      · simp [openPreimage,hjraw,hr,pinList,openWire,p,htri] at hj ⊢
        ext
        all_goals simp [hj]
    · let p : I × Bool := (i.1,true)
      have hj : ρ i 2 = j := by
        simpa only [hjraw] using Equiv.apply_symm_apply (ρ i) j
      by_cases hr : (R p).1 = r
      · cases hb : (R p).2
        · have he : R p = (r,false) := Prod.ext hr hb
          have back : R (R (r,false)) = p := by rw [← he]; exact htri p
          simp [openPreimage,hjraw,hr,pinList,openPorts,otherDart,otherPort,
            openWire,p,htri,hb,back,hj]
        · have he : R p = (r,true) := Prod.ext hr hb
          have back : R (R (r,true)) = p := by rw [← he]; exact htri p
          simp [openPreimage,hjraw,hr,pinList,openPorts,otherDart,otherPort,
            openWire,p,htri,hb,back,hj]
      · simp [openPreimage,hjraw,hr,pinList,openWire,p] at hj ⊢
        ext
        all_goals simp [hj]
    · let p := R (R (i.1,true))
      have hj : ρ i 3 = j := by
        simpa only [hjraw] using Equiv.apply_symm_apply (ρ i) j
      by_cases hr : p.1 = r
      · cases hb : p.2
        · have he : p = (r,false) := Prod.ext hr hb
          have back : R (r,false) = (i.1,true) := by rw [← he]; exact htri (i.1,true)
          simp [openPreimage,hjraw,hr,pinList,openPorts,otherDart,otherPort,
            openWire,p,htri,hb,back,hj]
        · have he : p = (r,true) := Prod.ext hr hb
          have back : R (r,true) = (i.1,true) := by rw [← he]; exact htri (i.1,true)
          simp [openPreimage,hjraw,hr,pinList,openPorts,otherDart,otherPort,
            openWire,p,htri,hb,back,hj]
      · simp [openPreimage,hjraw,hr,pinList,openWire,p,htri] at hj ⊢
        ext
        all_goals simp [hj]

#print axioms open_bijective

end
end CutParityLaw.Triangles
