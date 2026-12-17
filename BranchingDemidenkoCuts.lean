import BranchingDemidenkoWitness
import UltrametricUnanchoredCut
namespace BranchingDemidenkoWitness
open TSPRealTours SelectedCutTours
def base (i j : V) : ℕ :=
  if i = j then 0 else if i.val/2 = j.val/2 then 1 else if i.val/4 = j.val/4 then 8 else 15
theorem base_nat : (∀ i j, base i j = base j i) ∧
    (∀ i j k, base i k ≤ max (base i j) (base j k)) ∧
    (∀ i j, base i j ≤ cost i j ∧ cost i j ≤ base i j + 2) ∧
    (∀ i j, cost i j = cost j i) := by decide +kernel
def width (d : Fin 2) : ℕ := if d = 0 then 2 else 4
def cut (d : Fin 2) (a i : V) : Bool := decide (i.val/width d = a.val/width d)
def inside (d : Fin 2) : ℕ := if d = 0 then 3 else 10
def between (d : Fin 2) : ℕ := if d = 0 then 8 else 15
theorem cert_nat : ∀ (d : Fin 2) (a : V),
    (∃ v, cut d a v = false) ∧ (∃ v, cut d a v = true) ∧ inside d + 2 < between d ∧
    (∀ i j, cut d a i = true → cut d a j = true → base i j ≤ between d) ∧
    (∀ i j, cut d a i = false → cut d a j = true → between d ≤ base i j) ∧
    (∀ i j, cut d a i = true → cut d a j = true → cost i j ≤ inside d) := by decide +kernel

theorem hierarchy_crossings (r : V) (tour : List V) (ht : IsTour r tour)
    (opt : ∀ l, IsTour r l →
      TSPRealTours.pathCost (fun i j => (cost i j : ℝ)) r tour r ≤ TSPRealTours.pathCost (fun i j => (cost i j : ℝ)) r l r)
    (d : Fin 2) (a : V) : crossing (cut d a) r tour r = 2 := by
  let c (i j : V) : ℝ := cost i j
  let U (i j : V) : ℝ := base i j
  have symC (i j : V) : c i j = c j i := by unfold c; exact_mod_cast base_nat.2.2.2 i j
  have symU (i j : V) : U i j = U j i := by unfold U; exact_mod_cast base_nat.1 i j
  have tri (i j k : V) : U i k ≤ max (U i j) (U j k) := by
    unfold U
    exact_mod_cast base_nat.2.1 i j k
  have low (i j : V) : U i j ≤ c i j := by unfold U c; exact_mod_cast (base_nat.2.2.1 i j).1
  refine UltrametricUnanchoredCut.every_optimum_all_cuts c U symC tri symU low
    (fun s => ∃ (e : Fin 2) (b : V), s = cut e b) r tour ht ?_ opt (cut d a) ⟨d,a,rfl⟩
  rintro s ⟨e,b,rfl⟩
  obtain ⟨h0,h1,hm,hi,hac,hci⟩ := cert_nat e b
  refine ⟨h0,h1,between e,inside e,2,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hm
  · intro i j hj hk
    unfold U
    exact_mod_cast hi i j hj hk
  · intro i j hj hk
    unfold U
    exact_mod_cast hac i j hj hk
  · intro i j hj hk _
    unfold c
    exact_mod_cast hci i j hj hk
  · intro i j _ _ _
    unfold c U
    have h : (cost i j : ℝ) ≤ (base i j : ℝ)+2 := by exact_mod_cast (base_nat.2.2.1 i j).2
    linarith
#print axioms hierarchy_crossings
end BranchingDemidenkoWitness
