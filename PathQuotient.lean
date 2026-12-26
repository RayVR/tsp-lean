import PathTransport
import TerminalRatio

/-!
# Tight quotients with two decompositions into paths

One model of the quotient cuts suffices. At the top use one
path decomposition. At other levels use two divisions at the
root. The child orders impose no conditions on these paths.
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

/-- One realization of the cut table suffices. Both decompositions
can use any pairs at the children. Only the root divisions must differ. -/
def PathQuotient (x : V → V → ℝ) {T : Finset V} (P : Finpartition T) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (u : Fin 4 → P.parts × Fin 4)
    (e : B → (P.parts × Fin 4) × (P.parts × Fin 4)),
    QuotientCuts x P u e ∧ Function.Bijective (pinList u e) ∧
    RegularShore (lower e) (Prod.fst ∘ u) ∧
    ∃ A D : PathPair u e, A.root.1 ≠ D.root.1

/-- Transfer all path decompositions at once between two realizations. -/
theorem transfer_paths {T : Finset V} {P : Finpartition T}
    {B D : Type} [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
    {u₀ : Fin 4 → P.parts × Fin 4} {e₀ : B → (P.parts × Fin 4) × (P.parts × Fin 4)}
    {u : Fin 4 → P.parts × Fin 4} {e : D → (P.parts × Fin 4) × (P.parts × Fin 4)}
    (hn : 2 ≤ Fintype.card P.parts)
    (hq₀ : QuotientCuts x P u₀ e₀) (hu₀ : Function.Bijective (pinList u₀ e₀))
    (hr₀ : RegularShore (lower e₀) (Prod.fst ∘ u₀))
    (hq : QuotientCuts x P u e) (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ A : PathPair u₀ e₀,
      ∃ C : PathPair (u ∘ σ) e, C.root = A.root := by
  classical
  obtain ⟨σ,β,hv,he⟩ := Triangles.match_cuts (Equiv.refl P.parts) hu₀ hr₀ hu hr
    (fun f => Nat.cast_injective (R := ℝ) ((hq f).trans (hq₀ f).symm))
  exact ⟨σ,fun A => A.transfer hu₀ (pinList_perm hu σ) hn β hv he⟩

/-- At the top of the construction one decomposition gives the full test. -/
theorem PathPair.terminalCutRule {T : Finset V} {P : Finpartition T}
    {B : Type} [Fintype B] [DecidableEq B] {u : Fin 4 → P.parts × Fin 4}
    {e : B → (P.parts × Fin 4) × (P.parts × Fin 4)} (A : PathPair u e)
    (hn : 2 ≤ P.parts.card) (hq : QuotientCuts x P u e)
    (hu : Function.Bijective (pinList u e))
    (hr : RegularShore (lower e) (Prod.fst ∘ u)) :
    TerminalCutRule x P := by
  classical
  intro D _ v d hd hv hreg
  rw [← Fintype.card_coe] at hn
  obtain ⟨σ,hσ⟩ := transfer_paths hn hq hu hr hd hv hreg
  obtain ⟨C,_⟩ := hσ A
  exact ⟨σ,C.uniform (pinList_perm hv σ) (regularShore_perm hreg σ) hn⟩

/-- The path laws give a connector for one root order. -/
theorem path_block_rule {T : Finset V} (P : Finpartition T)
    (hp : PathQuotient x P)
    {B : Type} [Fintype B] (u : Fin 4 → P.parts × Fin 4)
    (e : B → (P.parts × Fin 4) × (P.parts × Fin 4))
    (hq : QuotientCuts x P u e) : ¬ Obstruction u e := by
  intro ho
  classical
  obtain ⟨D,_,_,v,d,hd,hv,hr,A,C,hne⟩ := hp
  have hn : 2 ≤ Fintype.card P.parts := le_trans (by decide : 2 ≤ 3) ho.size
  obtain ⟨σ,hσ⟩ := transfer_paths hn hd hv hr hq ho.incidence ho.regular
  obtain ⟨E,hE⟩ := hσ A
  obtain ⟨F,hF⟩ := hσ C
  obtain ⟨τ,h₁,h₂⟩ := PathPair.sort_pairs E.root F.root E.pair F.pair (by rwa [hE,hF])
  let X := E.permute τ (0,E.root.2) (by decide : (0 : Fin 4) < 3) h₁
  let Y := F.permute τ (1,F.root.2) (by decide : (1 : Fin 4) < 3) h₂
  exact ho.failure (τ.trans σ) (X.connector Y rfl rfl
    (pinList_perm (pinList_perm ho.incidence σ) τ)
    (regularShore_perm (regularShore_perm ho.regular σ) τ) hn)

/-- A split with path decompositions preserves the recursive certificate. -/
theorem Chosen.split_of_paths {T : Finset V} (P : Finpartition T)
    (hP : TightQuotient x P) (hchild : ∀ A ∈ P.parts, Chosen x A)
    (hp : PathQuotient x P) : Chosen x T :=
  Chosen.split P hP hchild fun u e hq =>
    path_block_rule P hp u e hq

#print axioms transfer_paths
#print axioms PathPair.terminalCutRule
#print axioms path_block_rule
#print axioms Chosen.split_of_paths

end
end CutParityLaw
