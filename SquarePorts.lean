import GraphSquares

/-!
# Square caps on disjoint triangles of labels

A mark is one end of an edge. The permutation `R` puts three marks at each vertex.
At mark `p`, the internal edge joins the other two labels of the triangle.
The bit `t p` specifies the order of its two ports.
-/

namespace RailBridge

variable {I : Type}

def twin (p : I × Bool) : I × Bool := (p.1, !p.2)

@[simp] theorem twin_fst (p : I × Bool) : (twin p).1 = p.1 := rfl

@[simp] theorem twin_twin (p : I × Bool) : twin (twin p) = p := by simp [twin]

theorem twin_ne (p : I × Bool) : twin p ≠ p := by
  obtain ⟨i, b⟩ := p
  simp [twin]

def sidePort (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (p : I × Bool) (b : Bool) : (I × Bool) × Bool :=
  if b ^^ t p then (R (R p), true) else (R p, false)

def squareSlots (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool) :
    (I × Bool × Bool) ≃ ((I × Bool) × Bool) where
  toFun j := sidePort R t (j.1, j.2.2) j.2.1
  invFun j :=
    let p := if j.2 then R.symm (R.symm j.1) else R.symm j.1
    (p.1, j.2 ^^ t p, p.2)
  left_inv := by
    rintro ⟨i, b, d⟩
    cases b <;> cases h : t (i, d) <;> simp [sidePort, h]
  right_inv := by
    rintro ⟨i, b⟩
    cases b <;> simp [sidePort]

def squareCaps (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool) :
    Equiv.Perm ((I × Bool) × Bool) :=
  (squareSlots R t).permCongr (squareStep I)

theorem squareSlots_apply (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (i : I) (k b : Bool) :
    squareSlots R t (i, k, b) = sidePort R t (i, b) k := rfl

@[simp] theorem squareCaps_left (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (p : I × Bool) :
    squareCaps R t (sidePort R t p false) = sidePort R t p true := by
  change squareCaps R t (squareSlots R t (p.1, false, p.2)) = _
  rw [squareCaps, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  obtain ⟨i, b⟩ := p
  cases b <;> rfl

@[simp] theorem squareCaps_right (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (p : I × Bool) :
    squareCaps R t (sidePort R t p true) = sidePort R t (twin p) false := by
  change squareCaps R t (squareSlots R t (p.1, true, p.2)) = _
  rw [squareCaps, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  obtain ⟨i, b⟩ := p
  cases b <;> rfl

theorem sidePort_cases (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (j : (I × Bool) × Bool) : ∃ p k, sidePort R t p k = j := by
  obtain ⟨⟨i, k, b⟩, he⟩ := (squareSlots R t).surjective j
  exact ⟨(i, b), k, he⟩

theorem squareCaps_ne (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (j : (I × Bool) × Bool) : j.1 ≠ (squareCaps R t j).1 := by
  obtain ⟨p, k, rfl⟩ := sidePort_cases R t j
  have h₁ : R p ≠ R (R p) := fun h => hR (R p) (congrArg Prod.fst h)
  have h₂ : R p ≠ R (twin p) := fun h => twin_ne p (R.injective h).symm
  have h₃ : R (R p) ≠ R (R (twin p)) := fun h => h₂ (R.injective h)
  have h₄ : R p ≠ R (R (twin p)) := fun h =>
    hR (twin p) (by simpa using congrArg Prod.fst (R.injective h))
  have h₅ : R (R p) ≠ R (twin p) := fun h =>
    hR p (by simpa using congrArg Prod.fst (R.injective h).symm)
  cases k <;> simp only [squareCaps_left, squareCaps_right]
  · cases h : t p <;> simp [sidePort, h, h₁, h₁.symm]
  · cases h : t p <;> cases h' : t (twin p) <;> simp [sidePort, h, h', h₂, h₃, h₄, h₅]

end RailBridge
