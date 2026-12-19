import OpenPaths
import ChosenQuotient

/-!
# Tight quotients with two decompositions into paths

The root can select its port order after the children select their orders.
One order must give all three root laws.
-/

namespace CutParityLaw

open Finset FractionalCuts

noncomputable section

theorem pinList_perm {I B : Type} [Fintype I] [Fintype B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e)) (σ : Equiv.Perm (Fin 4)) :
    Function.Bijective (pinList (u ∘ σ) e) := by
  have heq : pinList (u ∘ σ) e =
      pinList u e ∘ Equiv.sumCongr σ (Equiv.refl (B × Bool)) := by
    funext x
    rcases x with j | ⟨b, s⟩
    · rfl
    · cases s <;> rfl
  rw [heq]
  exact hu.comp (Equiv.sumCongr σ (Equiv.refl (B × Bool))).bijective

theorem outlet_perm {I B : Type} [Fintype B]
    (g : B → I × I) (a : Fin 4 → I) (σ : Equiv.Perm (Fin 4)) (z : I → Bool) :
    outlet g (a ∘ σ) z = outlet g a z := by
  unfold outlet
  congr 1
  exact Equiv.sum_comp σ fun j => (z (a j)).toNat

theorem regularShore_perm {I B : Type} [Fintype B]
    {g : B → I × I} {a : Fin 4 → I}
    (hreg : RegularShore g a) (σ : Equiv.Perm (Fin 4)) :
    RegularShore g (a ∘ σ) :=
  ⟨hreg.loopless,
    fun v z hz => by rw [outlet_perm]; exact hreg.single v z hz,
    fun z hz => by rw [outlet_perm]; exact hreg.cut z hz⟩

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- Each realization admits two path decompositions for each pair of root states.
Different states can have different decompositions. -/
def PathQuotient (x : V → V → ℝ) {T : Finset V} (P : Finpartition T) : Prop :=
  ∀ {B : Type} [Fintype B] [DecidableEq B] (u : Fin 4 → P.parts × Fin 4)
    (e : B → (P.parts × Fin 4) × (P.parts × Fin 4)),
    QuotientCuts x P u e → Function.Bijective (pinList u e) →
    RegularShore (lower e) (Prod.fst ∘ u) →
    ∃ σ : Equiv.Perm (Fin 4), PathChoices (u ∘ σ) e

/-- The path laws give a connector for one root order. -/
theorem path_block_rule {T : Finset V} (P : Finpartition T)
    (hp : PathQuotient x P)
    {B : Type} [Fintype B] (u : Fin 4 → P.parts × Fin 4)
    (e : B → (P.parts × Fin 4) × (P.parts × Fin 4))
    (hq : QuotientCuts x P u e) : ¬ Obstruction u e := by
  intro ho
  classical
  obtain ⟨σ, hσ⟩ := hp u e hq ho.incidence ho.regular
  exact ho.failure σ (hσ.connector (pinList_perm ho.incidence σ)
    (regularShore_perm ho.regular σ))

/-- A split with path decompositions preserves the recursive certificate. -/
theorem Chosen.split_of_paths {T : Finset V} (P : Finpartition T)
    (hP : TightQuotient x P) (hchild : ∀ A ∈ P.parts, Chosen x A)
    (hp : PathQuotient x P) : Chosen x T :=
  Chosen.split P hP hchild fun u e hq =>
    path_block_rule P hp u e hq

#print axioms path_block_rule
#print axioms Chosen.split_of_paths

end
end CutParityLaw
