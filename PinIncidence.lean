import OpenShore

/-!
# Conservation of parity at the ports

Each port has one external end or one internal end.
The two ends of an internal edge contribute its cut multiplicity modulo two.
-/
namespace CutParityLaw

open Finset

noncomputable section

variable {I B : Type} [Fintype I] [Fintype B]

def pinList (u : Fin 4 → I × Fin 4) (e : B → (I × Fin 4) × (I × Fin 4)) :
    Fin 4 ⊕ B × Bool → I × Fin 4
  | .inl j => u j
  | .inr (b,false) => (e b).1
  | .inr (b,true) => (e b).2

omit [Fintype I] in
theorem internal_balance {e : B → (I × Fin 4) × (I × Fin 4)}
    (t : I → Pattern) (m : B → ℕ)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2).toNat = m b % 2 ∧
      (parity (t (e b).2.1) (e b).2.2).toNat = m b % 2)
    (f : I × Fin 4 → Bool) :
    let d (p : I × Fin 4) : ℕ := if f p then (parity (t p.1) p.2).toNat else 0
    Even ((∑ b, (d (e b).2 + d (e b).1)) + crossing e m f) := by
  intro d
  rw [crossing,← sum_add_distrib]
  refine even_sum _ (fun b _ => ?_)
  dsimp only [d]
  rw [(he b).1,(he b).2,Nat.even_iff]
  cases f (e b).1 <;> cases f (e b).2 <;> simp <;> omega

theorem pin_balance {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (r : Pattern) (t : I → Pattern) (m : B → ℕ)
    (hr : ∀ j, parity (t (u j).1) (u j).2 = parity r j)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2).toNat = m b % 2 ∧
      (parity (t (e b).2.1) (e b).2.2).toNat = m b % 2)
    (f : I × Fin 4 → Bool) :
    Even ((∑ i, pins (t i) (fun j => f (i,j))) + (crossing e m f + pins r (f ∘ u))) := by
  let d (p : I × Fin 4) : ℕ := if f p then (parity (t p.1) p.2).toNat else 0
  have hsum : ∑ i, pins (t i) (fun j => f (i,j)) =
      pins r (f ∘ u) + ∑ b, (d (e b).2 + d (e b).1) := by
    calc
      _ = ∑ x, d x := (Fintype.sum_prod_type d).symm
      _ = ∑ x, d (pinList u e x) :=
        (Equiv.sum_comp (Equiv.ofBijective _ hu) d).symm
      _ = _ := by
        rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
        simp only [Fintype.sum_bool,pinList,d,hr,pins,Function.comp_def]
  have ha := internal_balance (e := e) t m he f
  rw [hsum]
  convert (even_two_mul (pins r (f ∘ u))).add ha using 1
  ring

#print axioms internal_balance
#print axioms pin_balance

end
end CutParityLaw
