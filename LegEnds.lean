import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Endpoint parity and connection for one leg permutation

A permutation on `Option W` gives one step map on `W`.
The sum of endpoint values in `ZMod 2` keeps only the values at `σ none` and `σ (some ⊤)`.
If each step on `u ≠ ⊤` increases, all elements of `W` connect in one component.
-/

namespace TightChain

open Finset

/-- Give the next element of `W` for a permutation `σ` on `Option W`.
For `⊤`, this map gives `⊤`.
For each other element `u`, this map gives `(σ (some u)).getD ⊤`. -/
def legStep {W : Type} [LinearOrder W] [OrderTop W]
    (σ : Equiv.Perm (Option W)) (u : W) : W :=
  if u = ⊤ then ⊤ else (σ (some u)).getD ⊤

/-- Show that the sum of edge values in `ZMod 2` is equal to the sum at `(σ none).getD ⊤` and `(σ (some ⊤)).getD ⊤`. -/
theorem leg_parity {W : Type} [Fintype W] [LinearOrder W] [OrderTop W]
    (σ : Equiv.Perm (Option W)) (f : W → ZMod 2) :
    (∑ u, (f u + f (legStep σ u))) =
      f ((σ none).getD ⊤) + f ((σ (some ⊤)).getD ⊤) := by
  let g : Option W → ZMod 2 := fun x => f (x.getD ⊤)
  have hcomp : (∑ x : Option W, g (σ x)) = ∑ x : Option W, g x :=
    Equiv.sum_comp σ g
  rw [Fintype.sum_option, Fintype.sum_option] at hcomp
  have hstep :
      (∑ u : W, f (legStep σ u)) =
        f ⊤ + ∑ u ∈ univ.erase (⊤ : W), f ((σ (some u)).getD ⊤) := by
    rw [← add_sum_erase _ _ (mem_univ (⊤ : W))]
    simp only [legStep, if_pos rfl]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    simp [legStep, (mem_erase.mp hu).1]
  have hsome :
      (∑ u : W, g (σ (some u))) =
        g (σ (some ⊤)) + ∑ u ∈ univ.erase (⊤ : W), f ((σ (some u)).getD ⊤) :=
    (add_sum_erase _ _ (mem_univ (⊤ : W))).symm
  rw [hsome] at hcomp
  have hbase :
      f ⊤ + ∑ u : W, f u =
        f ((σ none).getD ⊤) + f ((σ (some ⊤)).getD ⊤) +
          ∑ u ∈ univ.erase (⊤ : W), f ((σ (some u)).getD ⊤) := by
    simpa [g, add_assoc] using hcomp.symm
  have htwo : (2 : ZMod 2) = 0 := rfl
  rw [sum_add_distrib, hstep]
  calc
    (∑ u : W, f u) + (f ⊤ + ∑ u ∈ univ.erase (⊤ : W), f ((σ (some u)).getD ⊤)) =
        (f ⊤ + ∑ u : W, f u) + ∑ u ∈ univ.erase (⊤ : W), f ((σ (some u)).getD ⊤) := by
          ring
    _ = (f ((σ none).getD ⊤) + f ((σ (some ⊤)).getD ⊤) +
          ∑ u ∈ univ.erase (⊤ : W), f ((σ (some u)).getD ⊤)) +
          ∑ u ∈ univ.erase (⊤ : W), f ((σ (some u)).getD ⊤) := by
          rw [hbase]
    _ = f ((σ none).getD ⊤) + f ((σ (some ⊤)).getD ⊤) +
          2 * ∑ u ∈ univ.erase (⊤ : W), f ((σ (some u)).getD ⊤) := by
          ring
    _ = f ((σ none).getD ⊤) + f ((σ (some ⊤)).getD ⊤) := by
          rw [htwo, zero_mul, add_zero]

/-- Show that a Boolean map `f` is constant on `W` if `f u = f (legStep σ u)` for all `u`. -/
theorem leg_connected {W : Type} [Fintype W] [LinearOrder W] [OrderTop W]
    (σ : Equiv.Perm (Option W))
    (h : ∀ u : W, u ≠ ⊤ → u < (σ (some u)).getD ⊤)
    (f : W → Bool) (hf : ∀ u, f u = f (legStep σ u)) :
    ∀ a b, f a = f b := by
  have htop (u : W) : f u = f ⊤ := by
    by_cases hu : f u = f ⊤
    · exact hu
    · exfalso
      let S : Finset W := univ.filter fun x => f x ≠ f ⊤
      have hne : S.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩
      let m : W := S.max' hne
      have hmS : m ∈ S := max'_mem S hne
      have hmne : f m ≠ f ⊤ := (mem_filter.mp hmS).2
      have hmtop : m ≠ ⊤ := fun hm => hmne (by rw [hm])
      have hlt : m < legStep σ m := by
        simpa [legStep, hmtop] using h m hmtop
      have hfm : f (legStep σ m) ≠ f ⊤ := by
        rw [← hf m]
        exact hmne
      have hmem : legStep σ m ∈ S := mem_filter.mpr ⟨mem_univ _, hfm⟩
      exact (not_lt_of_ge (le_max' S _ hmem)) hlt
  intro a b
  rw [htop a, htop b]

#print axioms leg_parity
#print axioms leg_connected

end TightChain
