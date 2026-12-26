import ClassJoins
import LayerMetric

/-!
# A projection for disjoint terminal classes

Each layer contains one vertex from each class. After all other layers
go to the root, the used edges connect that layer. The original union
can have many components.
-/

namespace RailBridge.SharedJoins
open Finset Binary
noncomputable section
local notation "𝔽" => ZMod 2

open Layers TSPRealTours

variable {V E I : Type} [Fintype E] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {g : E → (I × V) × (I × V)} {a : E → 𝔽} {J : V → E → 𝔽}

private theorem projected_constant (r : V) (i : I)
    (hj : ∀ k, HasOdd g (univ.filter fun p => p.2 = k) (J k))
    (f : V → Bool)
    (hf : ∀ e, 0 < load a J e → f (project r i (g e).1) = f (project r i (g e).2)) :
    ∀ u v, f u = f v := by
  let h (p : I × V) : 𝔽 := if f (project r i p) = f r then 0 else 1
  have hz (k : V) : f k = f r := by
    have he : (∑ p ∈ univ.filter (fun p : I × V => p.2 = k), h p) = 0 := by
      rw [← hj]
      apply sum_eq_zero
      intro e _
      by_cases hp : load a J e = 0
      · rw [((load_zero _).mp hp).2 k,zero_mul]
      simp [diff,h,hf e (Nat.pos_of_ne_zero hp)]
    rw [sum_filter,Fintype.sum_prod_type] at he
    have hs : h (i,k) = 0 := by
      simpa [sum_eq_single_of_mem i (mem_univ i) (f := fun j => h (j,k))
        (fun j _ hji => by simp [h,project,hji])] using he
    simpa [h,project] using hs
  exact fun u v => (hz u).trans (hz v).symm

variable [Nontrivial V]

/-- The same union of joins projects to a connected even walk on each layer. -/
theorem projected_tour (r : V) (i : I) (ha : HasOdd g univ a)
    (hj : ∀ k, HasOdd g (univ.filter fun p => p.2 = k) (J k))
    (c : V → V → ℝ) (cs : ∀ v w, c v w = c w v) (cd : ∀ v, c v v = 0)
    (ct : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      ∑ e, (load a J e : ℝ) * c (project r i (g e).1) (project r i (g e).2) := by
  classical
  let B := Σ e, Fin (load a J e)
  let d (b : B) := (project r i (g b.1).1,project r i (g b.1).2)
  have hpar (f : V → 𝔽) : (∑ b, (f (d b).1 + f (d b).2)) = 0 := by
    have h := (toggle_flow (L := Prod.snd) hj).mpr ha (f ∘ project r i)
    simpa only [B,d,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,load_parity,diff,CharTwo.sub_eq_add,Function.comp_apply] using h
  have hconn (f : V → Bool) (hf : ∀ b, f (d b).1 = f (d b).2) : ∀ u v, f u = f v :=
    projected_constant r i hj f fun e h => hf ⟨e,⟨0,h⟩⟩
  obtain ⟨l,hl,hc⟩ := parity_tour r d hpar hconn
  exact ⟨l,hl,by simpa [d,B,Fintype.sum_sigma] using hc c cs cd ct⟩

/-- The costs add over the projections. No edges between components need payment. -/
theorem Within.project [Nonempty I] (r : V) (c : V → V → ℝ)
    (cs : ∀ v w, c v w = c w v) (cd : ∀ v, c v v = 0)
    (ct : ∀ u v w, c u w ≤ c u v + c v w) {B : ℝ}
    (hw : Within g Prod.snd (fun e => price r c (g e).1 (g e).2) (Fintype.card I * B)) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ B := by
  obtain ⟨a,J,ha,hj,hc⟩ := hw
  choose l hl hv using fun i => projected_tour r i ha hj c cs cd ct
  by_contra! hn
  have he : (Fintype.card I : ℝ) * B < ∑ i, pathCost c r (l i) r := by
    simpa using sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => hn _ (hl i))
  apply (not_lt_of_ge hc)
  simp only [price,mul_sum]
  rw [sum_comm]
  exact he.trans_le (sum_le_sum fun i _ => hv i)

#print axioms projected_tour
#print axioms Within.project

end
end RailBridge.SharedJoins
