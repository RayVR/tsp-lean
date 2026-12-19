import KFiveBoundary
import PinIncidence

/-!
# The complete graph on five vertices as a block

Each child can use all orders of its four ports.
A child receives the uniform distribution on pairs in each order.
-/

namespace CutParityLaw.KFive

open Finset

noncomputable section

def pair : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

variable (ρ : Fin 4 → Equiv.Perm (Fin 4))

def rootPorts (j : Fin 4) : Fin 4 × Fin 4 := (j,ρ j j)

def inner (b : Fin 6) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  (((pair b).1,ρ (pair b).1 (pair b).2),((pair b).2,ρ (pair b).2 (pair b).1))

theorem pins_once : Function.Bijective (pinList (rootPorts ρ) (inner ρ)) := by
  let d : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 :=
    ⟨fun p => (p.1,ρ p.1 p.2),fun p => (p.1,(ρ p.1).symm p.2),
      by intro p; simp,by intro p; simp⟩
  let r := fun _ : Fin 4 => Equiv.refl (Fin 4)
  have h : Function.Bijective (pinList (rootPorts r) (inner r)) := by
    unfold Function.Bijective Function.Injective Function.Surjective
    dsimp only [r]
    decide
  have hd : pinList (rootPorts ρ) (inner ρ) = d ∘ pinList (rootPorts r) (inner r) := by
    funext x
    rcases x with j | ⟨b,_|_⟩ <;> rfl
  rw [hd]
  exact d.bijective.comp h

theorem distinct : ∀ b, (pair b).1 ≠ (pair b).2 := by decide

theorem connector : Connector (rootPorts ρ) (inner ρ) := by
  intro k
  obtain ⟨μ,r,m,hm,hu,ht⟩ := lift (corner_valid k)
  choose t ht' he using fun i => hu.reorder ht i (ρ i).symm
  have hh (x i j) : parity (t i x) (ρ i j) = child (r x) (m x) i j := by
    simpa using he i x (ρ i j)
  have heq (x i j) (h : i ≠ j) :
      (parity (t i x) (ρ i j)).toNat = m x i j % 2 := by
    rw [hh,child,if_neg h]
    have hmod : m x i j % 2 = 0 ∨ m x i j % 2 = 1 := by omega
    rcases hmod with h0 | h1 <;> simp [*]
  refine ⟨_,_,μ,r,fun x i => t i x,fun x b => m x (pair b).1 (pair b).2,
    hm.nonneg,hm.root,fun i => ⟨corner 0,ht' i,corner_valid 0⟩,?_,?_,?_⟩
  · intro x f hf v w
    by_contra hn
    obtain ⟨i,j,hij,hne⟩ := hm.conn x f ⟨v,w,hn⟩
    have hp : ∀ i j : Fin 4, i ≠ j → ∃ b, pair b = (i,j) ∨ pair b = (j,i) := by decide
    obtain ⟨b,hb⟩ := hp i j (by rintro rfl; exact hne rfl)
    have hc := hf b
    simp only [lower,inner,mem_filter,mem_univ,true_and] at hc
    rcases hb with hb|hb <;> rw [hb] at hc
    · exact hne (hc hij)
    · exact hne (hc ((hm.symm x j i).symm ▸ hij)).symm
  · intro x
    apply pin_balance (pins_once ρ)
    · intro j
      simp [rootPorts,hh,child]
    · intro b
      exact ⟨heq x _ _ (distinct b),
        (heq x _ _ (distinct b).symm).trans (congrArg (· % 2) (hm.symm x _ _))⟩
  · exact fun b => (hm.cost (pair b).1 (pair b).2).trans (by norm_num)

#print axioms pins_once
#print axioms connector

end
end CutParityLaw.KFive
