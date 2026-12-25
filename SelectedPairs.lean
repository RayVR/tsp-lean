import VariablePairPrice

/-!
# A spanning selection of pairs

Use any disjoint pairs between the groups of vertices. Other edges are allowed.
The alternating colors must separate a pair in each cut of size two on
the graph of the selected pairs. With minimum cut three this is automatic.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Equiv.Perm (I × Bool)} {u v : J → I × Bool} {site : I → B}
open Chords
variable {U : I → I × Bool → 𝔽} {F : Finset (I × Bool)} {w : I × Bool → ℝ}
variable [Fintype B] [DecidableEq B] [Nonempty B]

/-- The groups have free internal connections. No local circuit condition is necessary.
Edges outside the selected pairs can join different groups. -/
theorem selected_pair_price (hf : ∀ p ∈ F, site p.1 = site (R p).1)
    (hi : ∀ f : I → 𝔽, (∀ p ∈ F, f p.1 = f (R p).1) →
      ∃ g : B → 𝔽, ∀ i, f i = g (site i))
    (hp : ∀ j (g : B → 𝔽), g (site (u j).1) + g (site (R (u j)).1) =
      g (site (v j).1) + g (site (R (v j)).1))
    (hu : Function.Injective u) (hv : Function.Injective v) (hap : ∀ j k, u j ≠ v k)
    (ho : ∀ j, site (u j).1 ≠ site (R (u j)).1)
    (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p) (hz : ∀ p ∈ F, w p = 0)
    (h2 : ∀ f : B → Bool, (∃ a b, f a ≠ f b) →
      2 ≤ (univ.filter fun j => f (site (u j).1) ≠ f (site (R (u j)).1)).card)
    (h3 : ∀ f : B → Bool, (∃ a b, f a ≠ f b) →
      (∀ j, code U univ (R (u j)) + code U univ (R (v j)) = 1 →
        f (site (u j).1) = f (site (R (u j)).1)) →
      3 ≤ (univ.filter fun j => f (site (u j).1) ≠ f (site (R (u j)).1)).card) :
    ∃ D : Fin 3 → Finset I, (∀ i, (univ.filter fun k => i ∈ D k).card = 2) ∧
      (∑ k, cheaper R U w (D k)) ≤ 2 * ∑ p, w p := by
  let g (j) := (site (u j).1,site (R (u j)).1)
  let A := univ.filter fun j => code U univ (R (u j)) + code U univ (R (v j)) = 1
  have ha (j) : j ∈ A ↔ code U univ (R (u j)) + code U univ (R (v j)) = 1 := by simp [A]
  have hl (j) : site (v j).1 ≠ site (R (v j)).1 := by
    intro he
    let b (t : B) : 𝔽 := if t = site (u j).1 then 1 else 0
    have hh := hp j b
    rw [he,bit_cancel] at hh
    simp [b,(ho j).symm] at hh
  have hik := fun f (h : ∀ p, site p.1 = site (R p).1 → f p.1 = f (R p).1) =>
    hi f fun p he => h p (hf p he)
  apply variable_pair_price (g := g) (F := F) hr hU hw ho h2 _ _ _ ha
    (pair_allowance (B := B) hw hu hv hap hz A)
  · intro f hn h
    exact h3 f hn fun j hj => h j ((ha j).mpr hj)
  · intro T ht
    refine connects_of_groups hi hp T fun b hb i l => ?_
    exact Turns.label_const ht b hb _ _
  intro S hs
  let s (j) : 𝔽 := if j ∈ S then 1 else 0
  have hc : Conserved R u site s := by
    intro b
    simp only [s,ite_mul,one_mul,zero_mul,← sum_filter,filter_univ_mem]
    exact hs b
  obtain ⟨x,hx,hxs⟩ := partial_lift hik hu hap (fun j => ⟨ho j,hl j⟩) hc
  exact ⟨x,hx,fun j => by rw [hxs j]; simp [s]⟩

/-- Minimum cut three on the graph with one edge per selected pair is sufficient.
The Euler circuit and the assignment of prices are arbitrary. -/
theorem selected_three_price (hf : ∀ p ∈ F, site p.1 = site (R p).1)
    (hi : ∀ f : I → 𝔽, (∀ p ∈ F, f p.1 = f (R p).1) →
      ∃ g : B → 𝔽, ∀ i, f i = g (site i))
    (hp : ∀ j (g : B → 𝔽), g (site (u j).1) + g (site (R (u j)).1) =
      g (site (v j).1) + g (site (R (v j)).1))
    (hu : Function.Injective u) (hv : Function.Injective v) (hap : ∀ j k, u j ≠ v k)
    (ho : ∀ j, site (u j).1 ≠ site (R (u j)).1)
    (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p) (hz : ∀ p ∈ F, w p = 0)
    (h3 : ∀ f : B → Bool, (∃ a b, f a ≠ f b) →
      3 ≤ (univ.filter fun j => f (site (u j).1) ≠ f (site (R (u j)).1)).card) :
    ∃ D : Fin 3 → Finset I, (∀ i, (univ.filter fun k => i ∈ D k).card = 2) ∧
      (∑ k, cheaper R U w (D k)) ≤ 2 * ∑ p, w p :=
  selected_pair_price hf hi hp hu hv hap ho hr hU hw hz
    (fun f hn => le_trans (by decide : 2 ≤ 3) (h3 f hn)) (fun f hn _ => h3 f hn)

#print axioms selected_pair_price
#print axioms selected_three_price

end
end RailBridge.Pairs
