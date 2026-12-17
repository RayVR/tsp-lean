import TriplePush
import TransportWeights
import ExpandTriples

/-!
# Contraction by one vertex

Contraction removes one vertex from a cell with four or more vertices
and a minimum internal mass of two. The remaining vertices of the cell have equal roles.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem count_contraction (S : Finset V) (hs : 1 ≤ S.card)
    (q : Option {v // v ∉ S} → ℕ) :
    (∑ a, q (cellLabel S a)) =
      (∑ b : Fin (S.card-1) ⊕ {v // v ∉ S}, q (collapse b)) + q none := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ S),Fintype.sum_sum_type]
  have hin (a : {v // v ∈ S}) : cellLabel S a = none := (cellLabel_none _ _).mpr a.property
  have hout (a : {v // v ∉ S}) : cellLabel S a = some a := (cellLabel_some _ _ _).mpr rfl
  simp only [hin,hout,collapse,sum_const,card_univ,Fintype.card_coe,Fintype.card_fin,
    smul_eq_mul]
  have h : S.card * q none = (S.card-1) * q none + q none := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hs]
  rw [h]
  omega

theorem shrink_triples {U : V → V → V → ℝ} (hu : TripleWeights U)
    (S : Finset V) (hS : 4 ≤ S.card) (hm : 2 ≤ tripleMass U S) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (g : W → Option {v // v ∉ S})
      (T : W → W → W → ℝ), TripleWeights T ∧ Function.Surjective g ∧
      (∀ q : Option {v // v ∉ S} → ℕ, (∑ a, q (cellLabel S a)) =
        (∑ b, q (g b)) + q none) ∧
      ∀ f : Option {v // v ∉ S} → Option {v // v ∉ S} → Option {v // v ∉ S} → ℝ,
        payment T (fun a b c => f (g a) (g b) (g c)) =
          payment U (fun a b c => f (cellLabel S a) (cellLabel S b) (cellLabel S c)) -
            2 * f none none none := by
  let m := S.card-1
  let B := {v // v ∉ S}
  let W := Fin m ⊕ B
  let g := (collapse : W → Option B)
  let R := cellReduction U S
  let T := expand m R
  have h3 : 3 ≤ m := by dsimp [m]; omega
  have hn := count_contraction S (by omega)
  have ha := cellReduction_arms hu S
  have hc := cellReduction_centers hu S
  have hp (f : Option B → Option B → Option B → ℝ) :
      payment T (fun a b c => f (g a) (g b) (g c)) =
        payment U (fun a b c => f (cellLabel S a) (cellLabel S b) (cellLabel S c)) -
          2 * f none none none :=
    by
      unfold T g
      rw [← push_payment,expand_push h3 R ha hc (cellReduction_diag hu S)]
      exact cellReduction_payment U S f
  have hs : Function.Surjective g := by
    rintro (_|b)
    · exact ⟨.inl ⟨0,by omega⟩,rfl⟩
    exact ⟨.inr b,rfl⟩
  refine ⟨W,inferInstance,inferInstance,g,T,?_,hs,hn,hp⟩
  apply transport_weights hu hn hp _ (expand_nonneg h3 (cellReduction_nonneg hu hm))
    (expand_swap23 ha) (expand_swap12 hc) (fun a b => (expand_repeat R b a).2.2)
  · rintro (i|i) (j|j) hh <;> simp [collapse] at hh
    · exact expand_twin R i j
    · subst j
      intros
      rfl
  · rintro (i|i) (j|j) <;> simp [collapse]

#print axioms shrink_triples
end
end FractionalCuts
