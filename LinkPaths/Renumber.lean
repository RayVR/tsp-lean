import SixBlocks.Varied

/-!
# Ports at degree six

A choice of six ports at each vertex represents each edge exactly
once at both ends. This allows another replacement at every vertex.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {g : E → V × V}

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem ports_injective {a : V × Hub ≃ E × Bool} (ha : baseSix a = g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) :
    Function.Injective (fun w => (a (v,w)).1) := by
  let p (u : E × Bool) := if u.2 then (g u.1).2 else (g u.1).1
  have h (w : Hub) : p (a (v,w)) = v := by
    have hp (u : E × Bool) : p u = (a.symm u).1 := by
      rcases u with ⟨e,b⟩
      cases b <;> simp [p,← ha,baseSix]
    rw [hp,a.symm_apply_apply]
  intro w z hw
  change (a (v,w)).1 = (a (v,z)).1 at hw
  have H := (h w).trans (h z).symm
  have hb : (a (v,w)).2 = (a (v,z)).2 := by
    unfold p at H
    rw [hw] at H
    cases hu : (a (v,w)).2 <;> cases hv : (a (v,z)).2 <;>
      simp [hu,hv,hl,Ne.symm (hl _)] at H ⊢
  exact (Prod.mk.inj (a.injective (Prod.ext hw hb))).2

theorem number_ports (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 6 * ∑ v, q v) :
    ∃ a : V × Hub ≃ E × Bool, baseSix a = g ∧
      ∀ v, Function.Injective (fun w => (a (v,w)).1) := by
  let p (u : E × Bool) := if u.2 then (g u.1).2 else (g u.1).1
  have he (v : V) : Fintype.card Hub = Fintype.card {u // p u = v} := by
    have h := hr (fun i => if i = v then 1 else 0)
    rw [Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,p,Bool.false_eq_true,↓reduceIte]
    simpa [Hub,add_comm] using h.symm
  let t (v) : Hub ≃ {u // p u = v} := Fintype.equivOfCardEq (he v)
  let a := (Equiv.sigmaEquivProd V Hub).symm.trans
    ((Equiv.sigmaCongrRight t).trans (Equiv.sigmaFiberEquiv p))
  have h (v : V) (w : Hub) : p (a (v,w)) = v := (t v w).property
  have hh (u : E × Bool) : (a.symm u).1 = p u := by
    rw [← h (a.symm u).1 (a.symm u).2,Prod.mk.eta,a.apply_symm_apply]
  have ha : baseSix a = g := by ext e <;> simp [baseSix,hh,p]
  exact ⟨a,ha,ports_injective ha hl⟩

#print axioms number_ports

end
end RailBridge.SixBlock
