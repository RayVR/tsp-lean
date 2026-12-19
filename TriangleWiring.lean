import TriangleCoin
import CyclePairOrder

/-!
# Arbitrary port orders in a triangle graph

Each end of a label has one incoming edge and one outgoing edge.
A permutation at each label gives the port order.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

open Cycle

private theorem parity_unique (p q : Pattern) (h : ∀ j, parity p j = parity q j) : p = q := by
  decide +revert

private theorem last_state (p : Pattern) : p.1 = 3 ↔ ∀ i j, parity p i = parity p j := by
  decide +revert

theorem reorder_uniform {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {t : Ω → Pattern}
    (ht : Projects μ t (corner 0)) (ρ : Equiv.Perm (Fin 4)) :
    Projects μ (fun x => reorderPattern ρ (t x)) (corner 0) := by
  intro s b
  let p := reorderPattern ρ.symm (s,b)
  have hp (j) : parity p j = parity (s,b) (ρ j) := by
    simpa only [Equiv.symm_apply_apply] using reorderPattern_parity ρ.symm (s,b) (ρ j)
  have he (x) : reorderPattern ρ (t x) = (s,b) ↔ t x = p := by
    constructor
    · intro h
      apply parity_unique
      intro j
      rw [← reorderPattern_parity ρ (t x) j,h,hp]
    intro h
    apply parity_unique
    intro j
    obtain ⟨l,rfl⟩ := ρ.surjective j
    rw [reorderPattern_parity,h,hp]
  have hs : p.1 = 3 ↔ s = 3 := by
    change p.1 = 3 ↔ ((s,b) : Pattern).1 = 3
    rw [last_state,last_state]
    simp_rw [hp]
    constructor
    · intro h i j
      simpa only [Equiv.apply_symm_apply] using h (ρ.symm i) (ρ.symm j)
    exact fun h i j => h (ρ i) (ρ j)
  simp_rw [he]
  rw [show p = (p.1,p.2) from rfl,ht]
  have hzero (a : Fin 4) (c : Bool) :
      corner 0 a c = if a = 3 then 0 else 1/6 := by
    fin_cases a <;> simp +decide [corner]
  rw [hzero,hzero,if_congr hs rfl rfl]

def wire (R : Equiv.Perm (I × Bool)) (ρ : I → Equiv.Perm (Fin 4)) (p : I × Bool) :
    (I × Fin 4) × (I × Fin 4) :=
  ((p.1,ρ p.1 (if p.2 then 2 else 0)),((R p).1,ρ (R p).1 (if (R p).2 then 3 else 1)))

variable (R : Equiv.Perm (I × Bool)) (ρ : I → Equiv.Perm (Fin 4))

omit [DecidableEq I] in
theorem wire_total (d : I × Fin 4 → ℕ) :
    (∑ i, ∑ j, d (i,j)) = ∑ b, (d (wire R ρ b).2 + d (wire R ρ b).1) := by
  let inc (p : I × Bool) := d (p.1,ρ p.1 (if p.2 then 3 else 1))
  let out (p : I × Bool) := d (p.1,ρ p.1 (if p.2 then 2 else 0))
  change _ = ∑ p, (inc (R p) + out p)
  rw [sum_add_distrib,Equiv.sum_comp R inc,Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (ρ i) (fun j => d (i,j))]
  simp only [Fin.sum_univ_four,Fintype.sum_bool,inc,out,↓reduceIte,Bool.false_eq_true]
  ac_rfl

#print axioms reorder_uniform
#print axioms wire_total

end
end CutParityLaw.Triangles
