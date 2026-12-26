import SixTreeCycles
import HalfRounding

/-!
# Correlated trees and joins on the original edge copies

Delete any root of a cycle-cut graph. Each of six rows is a tree
on the remaining vertices plus two edges at the root. The joins
partition the edges. Each repaired triple uses each edge twice.
-/

namespace CutParityLaw.Six

open Finset RailBridge FractionalCuts
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {g : E → V × V}

/-- Each edge occurs three times before repair and once in the joins.
Each initial set has a tree off the root and two edges at the root.
Each pair at the root occurs in one initial set. -/
def TreeLaw (g : E → V × V) (o : V) : Prop :=
  let S := univ.erase o
  ∃ H J : Row → E → ℕ,
    (∀ e, Loads (fun x => H x e) (fun x => J x e)) ∧
    (∀ x, Connected (core g S) (univ.filter fun e => 0 < H x e.val)) ∧
    (∀ x, (∑ e ∈ body g S, H x e) + 1 = S.card) ∧
    (∀ x, (∑ e ∈ rim g S, H x e) = 2) ∧
    (∀ i j : ↥(rim g S), i ≠ j → (∑ x, H x i.val * H x j.val) = 1) ∧
    ∀ x z, Even (crossing g (H x + J x) z)

/-- A single path division at the root suffices. No metric or price occurs in the law. -/
theorem tree_law (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : SubtourFeasible (graphPoint 4 g)) (o : V)
    (h : ∃ p : Fin 4 ≃ ↥(rim g (univ.erase o)), Top (core g (univ.erase o))
      (near g (univ.erase o) ∘ p)) : TreeLaw g o := by
  obtain ⟨p,hp⟩ := h
  let S := univ.erase o
  obtain ⟨b,d,_,hd,hj,hg⟩ := root_labels g hl o p
  have hn : Fintype.card E = 2 * Fintype.card V := by
    have h := HalfCuts.objective_const hx 1
    rw [graphPoint_cost 4 g _ (fun _ _ => rfl)] at h
    simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_one,mul_one,one_mul] at h
    norm_num at h
    exact_mod_cast (show (Fintype.card E : ℝ) = 2 * Fintype.card V by linarith)
  have hsize : Fintype.card ↥(body g S) + 2 = 2 * Fintype.card ↥S := by
    have hd' := Fintype.card_congr d
    rw [Fintype.card_sum,Fintype.card_fin,hn] at hd'
    have hs : S.card + 1 = Fintype.card V := by
      rw [← card_univ,show S = univ.erase o from rfl,card_erase_add_one (mem_univ _)]
    rw [Fintype.card_coe,← hs] at hd'
    change (body g S).card + 4 = 2 * (S.card + 1) at hd'
    rw [Fintype.card_coe,Fintype.card_coe]
    omega
  obtain ⟨H,J,hL,hc,hT,hr,hpairs,he⟩ := hp.correlated hsize
  have hb (e : ↥(body g S)) : d.symm e.val = .inl e := d.symm_apply_eq.mpr (hd e).symm
  refine ⟨fun x => H x ∘ d.symm,fun x => J x ∘ d.symm,fun e => hL (d.symm e),?_,?_,?_,?_,?_⟩
  · intro x
    simp only [Function.comp_apply,hb]
    exact hc x
  · intro x
    rw [sum_subtype (body g S) (fun _ => Iff.rfl)]
    simp only [Function.comp_apply,hb]
    exact (hT x).trans (Fintype.card_coe S)
  · intro x
    rw [sum_subtype (rim g S) (fun _ => Iff.rfl),← Equiv.sum_comp p]
    simp only [Function.comp_apply,← hj,Equiv.symm_apply_apply]
    exact hr x
  · intro i j hij
    obtain ⟨u,rfl⟩ := p.surjective i
    obtain ⟨v,rfl⟩ := p.surjective j
    simp only [Function.comp_apply,← hj,Equiv.symm_apply_apply]
    exact hpairs u v (fun h => hij (congrArg p h))
  intro x z
  exact (crossing_transfer (H x + J x) b d hg z).symm ▸ he x (z ∘ b)

/-- Six rooted trees with an exact repair partition at any root of a cycle-cut point. -/
theorem cycle_tree_law (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : SubtourFeasible (graphPoint 4 g)) (h : HasStrictCycleCuts (graphPoint 4 g)) (o : V) :
    TreeLaw g o := by
  haveI : Nontrivial V := subtourFeasible_nontrivial hx o
  obtain ⟨w,hw⟩ := exists_ne o
  have hS : IsTightCut (graphPoint 4 g) (univ.erase o) := by
    rw [← compl_singleton]
    exact isTightCut_compl hx.symm (isTightCut_singleton hx hw.symm)
  obtain ⟨p,hp⟩ := cycle_ordered hl hx h hS
  exact tree_law hl hx o ⟨p,hp.top⟩

#print axioms tree_law
#print axioms cycle_tree_law

end
end CutParityLaw.Six
