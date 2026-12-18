import FactorBits

/-!
# Choices on three-cycles

A local change on a three-cycle preserves each required port parity.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def trianglePorts (C : Equiv.Perm (I × Bool)) : Finset (I × Bool) :=
  univ.filter fun j ↦ C (C (C j)) = j

def triangleChoice (C : Equiv.Perm (I × Bool)) (D : Finset I)
    (P : Finset (I × Bool)) : Finset (I × Bool) :=
  univ.filter fun j ↦
    if j ∈ trianglePorts C then (C.symm j).1 ∉ D else j ∈ P

theorem trianglePorts_apply {C : Equiv.Perm (I × Bool)} {j : I × Bool}
    (hj : j ∈ trianglePorts C) : C j ∈ trianglePorts C := by
  simp only [trianglePorts, mem_filter, mem_univ, true_and] at hj ⊢
  exact congrArg C hj

theorem trianglePorts_symm {C : Equiv.Perm (I × Bool)} {j : I × Bool}
    (hj : j ∈ trianglePorts C) : C.symm j ∈ trianglePorts C := by
  simp only [trianglePorts, mem_filter, mem_univ, true_and] at hj ⊢
  have h₂ : C (C j) = C.symm j := by
    simpa using congrArg C.symm hj
  simpa using h₂

private theorem triangle_apply_apply {C : Equiv.Perm (I × Bool)} {j : I × Bool}
    (hj : j ∈ trianglePorts C) : C (C j) = C.symm j := by
  apply C.injective
  simpa [trianglePorts] using (mem_filter.mp hj).2

theorem triangle_symm_symm {C : Equiv.Perm (I × Bool)} {j : I × Bool}
    (hj : j ∈ trianglePorts C) : C.symm (C.symm j) = C j := by
  apply C.injective
  simpa using (triangle_apply_apply hj).symm

theorem triangleChoice_eq (C : Equiv.Perm (I × Bool)) (D : Finset I)
    (P : Finset (I × Bool)) :
    triangleChoice C D P = (P \ trianglePorts C) ∪
      (trianglePorts C \ (trianglePorts C).filter fun j ↦ (C.symm j).1 ∈ D) := by
  ext j
  by_cases hj : j ∈ trianglePorts C <;> simp [triangleChoice, hj]

theorem triangle_degree (C : Equiv.Perm (I × Bool)) (D : Finset I)
    (P : Finset (I × Bool))
    (hD : ∀ j ∈ trianglePorts C,
      (if j.1 ∈ D then 1 else 0) +
        (if (C j).1 ∈ D then 1 else 0) +
        (if (C.symm j).1 ∈ D then 1 else 0) = (1 : ℕ))
    (hp : ∀ j, (portDegree C P j : ZMod 2) =
      if j.1 ∈ D then 0 else 1) :
    ∀ j, (portDegree C (triangleChoice C D P) j : ZMod 2) =
      if j.1 ∈ D then 0 else 1 := by
  intro j
  by_cases hj : j ∈ trianglePorts C
  · have hjSymm := trianglePorts_symm hj
    have hss := triangle_symm_symm hj
    simp only [portDegree, triangleChoice, mem_filter, mem_univ, true_and,
      hj, hjSymm, if_pos, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hss]
    have hd := hD j hj
    by_cases h₀ : j.1 ∈ D <;> by_cases h₁ : (C j).1 ∈ D <;>
      by_cases h₂ : (C.symm j).1 ∈ D <;>
      simp [h₀, h₁, h₂] at hd ⊢
    all_goals decide
  · have hjSymm : C.symm j ∉ trianglePorts C := by
      intro h
      exact hj (by simpa using trianglePorts_apply h)
    simpa [portDegree, triangleChoice, hj, hjSymm] using hp j

theorem triangle_links (C : Equiv.Perm (I × Bool)) (D : Finset I)
    (P : Finset (I × Bool))
    (hD : ∀ j ∈ trianglePorts C,
      (if j.1 ∈ D then 1 else 0) +
        (if (C j).1 ∈ D then 1 else 0) +
        (if (C.symm j).1 ∈ D then 1 else 0) = (1 : ℕ))
    (g : I → Bool)
    (hg : ∀ j ∈ triangleChoice C D P, g j.1 = g (C j).1) :
    ∀ j ∈ P ∪ trianglePorts C, g j.1 = g (C j).1 := by
  intro j hj
  by_cases hjTri : j ∈ trianglePorts C
  · by_cases hjChoice : j ∈ triangleChoice C D P
    · exact hg j hjChoice
    · have hpredD : (C.symm j).1 ∈ D := by
        simpa [triangleChoice, hjTri] using hjChoice
      have hjD : j.1 ∉ D := by
        intro h
        have := hD j hjTri
        simp [h, hpredD] at this
      have hnextD : (C j).1 ∉ D := by
        intro h
        have := hD j hjTri
        simp [h, hpredD] at this
      have hnextTri := trianglePorts_apply hjTri
      have hpredTri := trianglePorts_symm hjTri
      have hnextChoice : C j ∈ triangleChoice C D P := by
        simp [triangleChoice, hnextTri, hjD]
      have hpredChoice : C.symm j ∈ triangleChoice C D P := by
        simp [triangleChoice, hpredTri, triangle_symm_symm hjTri, hnextD]
      have h₁ := hg (C j) hnextChoice
      have h₂ := hg (C.symm j) hpredChoice
      rw [triangle_apply_apply hjTri] at h₁
      simpa using h₂.symm.trans h₁.symm
  · have hjP : j ∈ P := (mem_union.mp hj).resolve_right hjTri
    apply hg j
    simp [triangleChoice, hjTri, hjP]

#print axioms RailBridge.triangle_degree
#print axioms RailBridge.triangle_links

end

end RailBridge
