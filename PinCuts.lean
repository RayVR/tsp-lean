import PinIncidence
import ShoreJoin
import ShoreCuts

/-!
# Cuts after substitution at four ports

Give each child one color. Count one unit for each change of color at a port.
This count bounds the change in the number of cut edges.
-/
namespace CutParityLaw

open Finset

noncomputable section


variable {I B : Type} [Fintype I] [Fintype B]
    {V E : I → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

theorem pin_total (hu : Function.Bijective (pinList u e)) (d : I × Fin 4 → ℕ) :
    (∑ i, ∑ j, d (i,j)) = (∑ j, d (u j)) + ∑ b, (d (e b).2 + d (e b).1) := by
  rw [← Fintype.sum_prod_type d,← Equiv.sum_comp (Equiv.ofBijective _ hu) d]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    Equiv.ofBijective_apply,pinList]

theorem outlet_join (f : (Σ i, V i) → Bool) :
    outlet (join g a e) (locate a ∘ u) f =
      (∑ i, crossing (g i) (fun _ => 1) (fun v => f ⟨i,v⟩)) + outlet e u (f ∘ locate a) := by
  simp only [outlet,crossing,Fintype.sum_sum_type,Fintype.sum_sigma,add_assoc,
    Function.comp_def,join]

theorem outlet_raise (hu : Function.Bijective (pinList u e)) (z : I × Fin 4 → Bool)
    (y : I → Bool) :
    outlet (lower e) (Prod.fst ∘ u) y ≤
      (∑ i, ∑ j : Fin 4, (y i ^^ z (i,j)).toNat) + outlet e u z := by
  rw [pin_total hu (fun p => (y p.1 ^^ z p).toNat)]
  unfold outlet crossing
  calc
    _ ≤ ((∑ b, ((y (e b).2.1 ^^ z (e b).2).toNat + (y (e b).1.1 ^^ z (e b).1).toNat)) +
        ∑ b, if z (e b).1 ≠ z (e b).2 then 1 else 0) +
        ((∑ j, (y (u j).1 ^^ z (u j)).toNat) + ∑ j, (z (u j)).toNat) := by
      apply add_le_add
      · rw [← sum_add_distrib]
        apply sum_le_sum
        intro b _
        simp only [lower]
        cases y (e b).1.1 <;> cases y (e b).2.1 <;>
          cases z (e b).1 <;> cases z (e b).2 <;> decide
      · rw [← sum_add_distrib]
        apply sum_le_sum
        intro j _
        simp only [Function.comp_apply]
        cases y (u j).1 <;> cases z (u j) <;> decide
    _ = _ := by ac_rfl

theorem outlet_isolated (hu : Function.Bijective (pinList u e)) (z : I × Fin 4 → Bool)
    (hz : ∀ b, z (e b).1 = true → z (e b).2 = false) :
    outlet e u z = ∑ i, ∑ j : Fin 4, (z (i,j)).toNat := by
  rw [pin_total hu (fun p => (z p).toNat),outlet,add_comm]
  apply congrArg ((∑ j, (z (u j)).toNat) + ·)
  apply sum_congr rfl
  intro b _
  specialize hz b
  cases h1 : z (e b).1 <;> cases h2 : z (e b).2 <;> simp [h1,h2] at hz ⊢

#print axioms pin_total
#print axioms outlet_join
#print axioms outlet_raise
#print axioms outlet_isolated

end
end CutParityLaw
