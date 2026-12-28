import BinaryAvoidance

/-!
# Binary chains of edge choices

Each face is a finite set of choices. Chains have coefficients modulo two.
The empty face has size zero. A face of size one has the empty face as its boundary.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

abbrev Chains (E : Type) := Finset E → ZMod 2

variable {E : Type} [DecidableEq E] {c d : Chains E} {S : Finset E}

def atVertex (v : E) (c : Chains E) : Chains E := fun S =>
  if v ∈ S then 0 else c (insert v S)

def cone (v : E) (c : Chains E) : Chains E := fun S =>
  if v ∈ S then c (S.erase v) else 0

theorem at_comm (u v : E) (c : Chains E) :
    atVertex u (atVertex v c) = atVertex v (atVertex u c) := by
  funext S
  by_cases he : u = v
  · rw [he]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [atVertex,hu,hv,he,Ne.symm he,insert_comm]

theorem at_self (v : E) (c : Chains E) : atVertex v (atVertex v c) = 0 := by
  funext S
  by_cases h : v ∈ S <;> simp [atVertex,h]

theorem at_cone (u v : E) (c : Chains E) :
    atVertex u (cone v c) + cone v (atVertex u c) = if u = v then c else 0 := by
  funext S
  by_cases he : u = v
  · subst u
    by_cases hv : v ∈ S
    · simp [atVertex,cone,hv,insert_erase hv]
    · simp [atVertex,cone,hv,erase_insert hv]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [atVertex,cone,hu,hv,he,Ne.symm he,erase_insert_of_ne he,CharTwo.add_self_eq_zero]

variable [Fintype E]

def bd (c : Chains E) : Chains E := ∑ v, atVertex v c

theorem bd_apply (c : Chains E) (S : Finset E) :
    bd c S = ∑ v, if v ∈ S then 0 else c (insert v S) := by
  simp only [bd,sum_apply,atVertex]

@[simp] theorem bd_zero : bd (0 : Chains E) = 0 := by
  funext S
  simp [bd_apply]

@[simp] theorem bd_add (c d : Chains E) : bd (c+d) = bd c + bd d := by
  funext S
  simp only [bd_apply, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split <;> simp

theorem bd_sum {I : Type} (f : I → Chains E) (A : Finset I) :
    bd (∑ i ∈ A, f i) = ∑ i ∈ A, bd (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih => simp [sum_insert hi,ih]

theorem bd_at (v : E) (c : Chains E) : bd (atVertex v c) = atVertex v (bd c) := by
  unfold bd
  simp_rw [at_comm _ v]
  funext S
  by_cases hv : v ∈ S <;> simp [atVertex,sum_apply,hv]

theorem bd_cone (v : E) (c : Chains E) : bd (cone v c) + cone v (bd c) = c := by
  have hc : cone v (bd c) = ∑ u, cone v (atVertex u c) := by
    funext S
    by_cases hv : v ∈ S <;> simp [cone, bd, sum_apply, hv]
  rw [hc, bd, ← sum_add_distrib]
  simp [at_cone]

theorem bd_bd (c : Chains E) : bd (bd c) = 0 := by
  change bd (∑ u, atVertex u c) = 0
  rw [bd_sum]
  change (∑ u, ∑ v, atVertex v (atVertex u c)) = 0
  rw [← Fintype.sum_prod_type (fun p : E × E => atVertex p.2 (atVertex p.1 c))]
  refine sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl)
  · rintro ⟨x,y⟩ _
    change atVertex y (atVertex x c) + atVertex x (atVertex y c) = 0
    rw [at_comm x y]
    funext S
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨x,y⟩ _ hn he
    have hxy : y = x := congrArg Prod.fst he
    subst y
    exact hn (at_self x c)


end
end RailBridge.StableTrees
