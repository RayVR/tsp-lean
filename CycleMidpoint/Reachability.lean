import CycleMidpoint.Connectivity
import Mathlib.Combinatorics.SimpleGraph.Path

namespace CycleMidpoint

variable {V : Type} [DecidableEq V]

/-- The graph induced by the vertices outside `D`. -/
def awayGraph (g : V → V → Prop)
    (hsymm : Symmetric g) (hirr : Irreflexive g) (D : Finset V) :
    SimpleGraph {u : V // u ∉ D} where
  Adj u v := g u v
  symm _ _ h := hsymm h
  loopless u h := hirr u h

omit [DecidableEq V] in
@[simp]
lemma awayGraph_adj (g : V → V → Prop)
    (hsymm : Symmetric g) (hirr : Irreflexive g) (D : Finset V)
    (u v : {w : V // w ∉ D}) :
    (awayGraph g hsymm hirr D).Adj u v ↔ g u v :=
  Iff.rfl

/-- The Boolean-label definition equals graph preconnectivity after deletion of `D`. -/
theorem connectedAway_iff_preconnected
    (g : V → V → Prop)
    (hsymm : Symmetric g) (hirr : Irreflexive g) (D : Finset V) :
    ConnectedAway g D ↔ (awayGraph g hsymm hirr D).Preconnected := by
  classical
  let G := awayGraph g hsymm hirr D
  constructor
  · intro hconnected u v
    let f : V → Bool := fun w ↦
      if hw : w ∉ D then decide (G.Reachable u ⟨w, hw⟩) else false
    have hedge : ∀ a ∉ D, ∀ b ∉ D, g a b → f a = f b := by
      intro a ha b hb hab
      have habG : G.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      have hreach : G.Reachable u ⟨a, ha⟩ ↔ G.Reachable u ⟨b, hb⟩ := by
        constructor
        · intro hua
          exact hua.trans habG.reachable
        · intro hub
          exact hub.trans habG.symm.reachable
      unfold f
      rw [dif_pos ha, dif_pos hb]
      exact decide_eq_decide.mpr hreach
    have heq := hconnected f hedge u u.property v v.property
    have hu : f u = true := by
      simp [f, u.property, G, SimpleGraph.Reachable.rfl]
    have hv : f v = true := heq.symm.trans hu
    simpa [f, v.property] using hv
  · intro hpre f hedge u hu v hv
    let u' : {w : V // w ∉ D} := ⟨u, hu⟩
    let v' : {w : V // w ∉ D} := ⟨v, hv⟩
    have hreach : G.Reachable u' v' := hpre u' v'
    have walk_const : ∀ {a b : {w : V // w ∉ D}} (p : G.Walk a b), f a.1 = f b.1 := by
      intro a b p
      induction p with
      | nil => rfl
      | @cons a b c hab p ih =>
          exact (hedge a a.property b b.property hab).trans ih
    exact hreach.elim walk_const

end CycleMidpoint
