import PathTurns
import BundleParity

/-!
# Prescribe the parities of two path segments independently

A bit at each root pin and a bit on each internal edge label
all child pins. The sum on each of the two colors at a child
has contributions from its root pins and its internal edges.
-/

namespace CutParityLaw.PathPair

open Finset RailBridge Bundle
noncomputable section
local notation "𝔽" => ZMod 2

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

omit [Fintype I] [Fintype B] [DecidableEq I] in
/-- Assign a bit to each child pin. -/
theorem assign (hu : Function.Bijective (pinList u e)) (f : Fin 4 → Bool) (S : Finset B) :
    ∃ c : I → Fin 4 → Bool, (∀ j, c (u j).1 (u j).2 = f j) ∧
      ∀ b, c (e b).1.1 (e b).1.2 = decide (b ∈ S) ∧
        c (e b).2.1 (e b).2.2 = decide (b ∈ S) := by
  let a : Fin 4 ⊕ B × Bool → Bool := Sum.elim f (fun p => decide (p.1 ∈ S))
  let σ := Equiv.ofBijective (pinList u e) hu
  let c (i : I) (j : Fin 4) := a (σ.symm (i,j))
  have h (x) : c (pinList u e x).1 (pinList u e x).2 = a x :=
    congrArg a (σ.symm_apply_apply x)
  exact ⟨c, fun j => h (.inl j), fun b => ⟨h (.inr (b,false)), h (.inr (b,true))⟩⟩

def outside (u : Fin 4 → I × Fin 4) (f : Fin 4 → Bool) (i : I) : 𝔽 :=
  ∑ j, if (u j).1 = i then bit (f j) else 0

theorem outside_sum (u : Fin 4 → I × Fin 4) (f : Fin 4 → Bool) :
    ∑ i, outside u f i = ∑ j, bit (f j) := by
  unfold outside
  rw [sum_comm]
  simp

theorem pin_sum (hu : Function.Bijective (pinList u e)) (f : Fin 4 → Bool) (S : Finset B)
    (c : I → Fin 4 → Bool) (hp : ∀ j, c (u j).1 (u j).2 = f j)
    (he : ∀ b, c (e b).1.1 (e b).1.2 = decide (b ∈ S) ∧
      c (e b).2.1 (e b).2.2 = decide (b ∈ S)) (i : I) :
    ∑ j, bit (c i j) = outside u f i + hit (lower e) S i := by
  let w (p : I × Fin 4) := if p.1 = i then bit (c p.1 p.2) else 0
  have hw : (∑ j, bit (c i j)) = ∑ p, w p := by
    rw [Fintype.sum_prod_type]
    simp [w,← ite_sum_zero]
  rw [hw,← Equiv.sum_comp (Equiv.ofBijective _ hu) w,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · simp [Equiv.ofBijective,w,pinList,hp,outside]
  unfold hit Paired.star
  rw [sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases ha : (e b).1.1 = i <;> by_cases hb : (e b).2.1 = i <;> by_cases h : b ∈ S <;>
    simp only [Equiv.ofBijective,Equiv.coe_fn_mk,Fintype.sum_bool,w,pinList,
      (he b).1,(he b).2,bit,lower] <;>
    simp [ha,hb,h,CharTwo.add_self_eq_zero]

theorem turn_sum (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (f : Fin 4 → Bool) (S : Finset B) (c : I → Fin 4 → Bool)
    (hp : ∀ j, c (u j).1 (u j).2 = f j)
    (he : ∀ b, c (e b).1.1 (e b).1.2 = decide (b ∈ S) ∧
      c (e b).2.1 (e b).2.2 = decide (b ∈ S)) (i : I) :
    turn (A.child i) (c i) =
      outside u (fun j => parity A.root j && f j) i + hit (lower e) (A.edges ∩ S) i := by
  have h := pin_sum hu (fun j => parity A.root j && f j) (A.edges ∩ S)
    (fun i j => parity (A.child i) j && c i j)
    (fun j => by simp [A.pins,hp]) (fun b => by
      simp only [(he b).1,(he b).2,mem_inter]
      rw [show parity (A.child (e b).1.1) (e b).1.2 = decide (b ∈ A.edges) from
          Bool.eq_iff_iff.mpr (by simpa using (A.ends b).1),
        show parity (A.child (e b).2.1) (e b).2.2 = decide (b ∈ A.edges) from
          Bool.eq_iff_iff.mpr (by simpa using (A.ends b).2)]
      by_cases h : b ∈ A.edges <;> simp [h]) i
  rw [← h]
  apply sum_congr rfl
  intro j _
  cases parity (A.child i) j <;> simp [bit]

#print axioms pin_sum
#print axioms turn_sum

end
end CutParityLaw.PathPair
