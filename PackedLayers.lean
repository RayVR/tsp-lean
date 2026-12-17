import LayerPrice

/-!
Each copy of an arc has a point near its tail.
-/

namespace DirectedGap

open Finset

noncomputable section

private def tailEquiv {E V : Type} [Fintype E] [Fintype V]
    (g : E → V × V) : E ≃ Σ v, {e : E // (g e).1 = v} :=
  (Equiv.sigmaFiberEquiv fun e => (g e).1).symm

private def packingEquiv {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    {L : ℕ} (g : E → V × V)
    (hdeg : ∀ v, Fintype.card {e : E // (g e).1 = v} = 2) :
    E × Fin L ≃ V × Fin (2 * L) :=
  (Equiv.prodCongr (tailEquiv g) (Equiv.refl (Fin L))).trans
    ((Equiv.sigmaProdDistrib (fun v => {e : E // (g e).1 = v}) (Fin L)).trans
      ((Equiv.sigmaCongrRight fun v =>
        Equiv.prodCongr (Fintype.equivOfCardEq (hdeg v)) (Equiv.refl (Fin L))).trans
        ((Equiv.sigmaCongrRight fun _ => finProdFinEquiv).trans
          (Equiv.sigmaEquivProd V (Fin (2 * L))))))

private theorem packingEquiv_fst {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    {L : ℕ} (g : E → V × V)
    (hdeg : ∀ v, Fintype.card {e : E // (g e).1 = v} = 2)
    (u : E × Fin L) :
    (packingEquiv g hdeg u).1 = (g u.1).1 := by
  simp [packingEquiv,tailEquiv]

/-- Each layer uses two points for each tail. The distances to the tails give an error bound. -/
theorem packed_layers {E V W : Type} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {L : ℕ} [NeZero L]
    (g : E → V × V)
    (hdeg : ∀ v, Fintype.card {e : E // (g e).1 = v} = 2)
    (a : V → W) (P : V × Fin (2*L) ↪ W)
    (ha : ∀ v, P (v,0) = a v)
    (c : W → W → ℝ) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (σ π : Equiv.Perm E)
    (hσ : ∀ e, (g (σ e)).1 = (g e).1)
    (hπ : ∀ e, (g (π e)).1 = (g e).2) :
    ∃ ι : (E × Fin L) ↪ W, (∀ v, a v ∈ Set.range ι) ∧
      ∀ S : Finset (Fin L),
        (∑ u, c (ι u) (ι (layered σ π S u))) ≤
          (S.card:ℝ) * (∑ e, c (a (g e).1) (a (g e).2)) +
            ∑ v, ∑ i, (c (P (v,i)) (a v) + c (a v) (P (v,i))) := by
  let e : E × Fin L ≃ V × Fin (2*L) := packingEquiv (L := L) g hdeg
  let ι : E × Fin L ↪ W := e.toEmbedding.trans P
  refine ⟨ι,?_,?_⟩
  · intro v
    refine ⟨e.symm (v,0),?_⟩
    simp only [ι,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Equiv.apply_symm_apply,ha]
  · intro S
    have he (u : E × Fin L) : (e u).1 = (g u.1).1 := packingEquiv_fst g hdeg u
    have hmiddle :
        (∑ u, c (a (g u.1).1) (a (g (layered σ π S u).1).1)) =
          (S.card:ℝ) * ∑ f, c (a (g f).1) (a (g f).2) := by
      rw [Fintype.sum_prod_type_right]
      calc
        _ = ∑ j : Fin L,
            if j ∈ S then ∑ f, c (a (g f).1) (a (g f).2) else 0 := by
          apply sum_congr rfl
          intro j _
          by_cases hj : j ∈ S
          · simp only [layer_city g σ π hσ hπ S, hj, if_true]
          · simp only [layer_city g σ π hσ hπ S, hj, if_false,h0,sum_const_zero]
        _ = _ := by simp [← sum_filter,mul_comm]
    have hleft :
        (∑ u, c (P (e u)) (a (g u.1).1)) =
          ∑ v, ∑ i, c (P (v,i)) (a v) := by
      calc
        _ = ∑ u, c (P (e u)) (a (e u).1) := by
          apply sum_congr rfl
          intro u _
          rw [he]
        _ = ∑ z : V × Fin (2*L), c (P z) (a z.1) :=
          Equiv.sum_comp e (fun z : V × Fin (2*L) => c (P z) (a z.1))
        _ = _ := Fintype.sum_prod_type _
    have hright :
        (∑ u, c (a (g (layered σ π S u).1).1) (P (e (layered σ π S u)))) =
          ∑ v, ∑ i, c (a v) (P (v,i)) := by
      calc
        _ = ∑ u, c (a (g u.1).1) (P (e u)) :=
          Fintype.sum_bijective (layered σ π S) (layered_bijective σ π S) _ _
            (fun _ => rfl)
        _ = ∑ u, c (a (e u).1) (P (e u)) := by
          apply sum_congr rfl
          intro u _
          rw [he]
        _ = ∑ z : V × Fin (2*L), c (a z.1) (P z) :=
          Equiv.sum_comp e (fun z : V × Fin (2*L) => c (a z.1) (P z))
        _ = _ := Fintype.sum_prod_type _
    calc
      (∑ u, c (ι u) (ι (layered σ π S u))) ≤
          ∑ u, (c (P (e u)) (a (g u.1).1) +
            c (a (g u.1).1) (a (g (layered σ π S u).1).1) +
            c (a (g (layered σ π S u).1).1) (P (e (layered σ π S u)))) := by
        apply sum_le_sum
        intro u _
        simp only [ι,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
        calc
          c (P (e u)) (P (e (layered σ π S u))) ≤
              c (P (e u)) (a (g u.1).1) +
                c (a (g u.1).1) (P (e (layered σ π S u))) := htri _ _ _
          _ ≤ c (P (e u)) (a (g u.1).1) +
              (c (a (g u.1).1) (a (g (layered σ π S u).1).1) +
                c (a (g (layered σ π S u).1).1) (P (e (layered σ π S u)))) :=
            add_le_add_left (htri _ _ _) _
          _ = _ := by ring
      _ = (∑ u, c (P (e u)) (a (g u.1).1)) +
          (∑ u, c (a (g u.1).1) (a (g (layered σ π S u).1).1)) +
          ∑ u, c (a (g (layered σ π S u).1).1) (P (e (layered σ π S u))) := by
        simp only [sum_add_distrib]
      _ = _ := by
        rw [hleft,hmiddle,hright]
        simp only [sum_add_distrib]
        ring

#print axioms packed_layers

end

end DirectedGap
