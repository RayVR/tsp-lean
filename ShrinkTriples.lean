import TriplePush
import TransportWeights
import ExpandTriples

/-!
# Contraction of triple weights

Each removed vertex costs one unit of internal triple weight.
Two markers can replace the vertices of a tight shore.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem count_contraction (S : Finset V) {m k : ℕ} (hs : S.card = m + k)
    (q : Option {v // v ∉ S} → ℕ) :
    (∑ a, q (cellLabel S a)) =
      (∑ b : Fin m ⊕ {v // v ∉ S}, q (collapse b)) + k * q none := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ S), Fintype.sum_sum_type]
  have hin (a : {v // v ∈ S}) : cellLabel S a = none :=
    (cellLabel_none _ _).mpr a.property
  have hout (a : {v // v ∉ S}) : cellLabel S a = some a :=
    (cellLabel_some _ _ _).mpr rfl
  simp only [hin,hout,collapse,sum_const,card_univ,Fintype.card_coe,
    Fintype.card_fin,smul_eq_mul,hs,Nat.add_mul]
  omega

/-- The marker count must support the remaining internal triples. -/
theorem contract_weights {U : V → V → V → ℝ} (hu : TripleWeights U)
    (S : Finset V) {m k : ℕ} (hs : S.card = m + k) (hm : 2 ≤ m)
    (hw : 2 * (k:ℝ) ≤ tripleMass U S)
    (hz : m = 2 → tripleMass U S = 2 * (k:ℝ)) :
    TripleWeights (expand m (cellReduction U S k)) ∧
    ∀ f : Option {v // v ∉ S} → Option {v // v ∉ S} → Option {v // v ∉ S} → ℝ,
      payment (expand m (cellReduction U S k)) (fun a b c =>
        f (collapse a) (collapse b) (collapse c)) =
      payment U (fun a b c => f (cellLabel S a) (cellLabel S b) (cellLabel S c)) -
        2 * k * f none none none := by
  let B := {v // v ∉ S}
  let R := cellReduction U S k
  have ha := cellReduction_arms hu S k
  have hc := cellReduction_centers hu S k
  have hd := cellReduction_diag hu S k
  have hp (f : Option B → Option B → Option B → ℝ) :
      payment (expand m R) (fun a b c => f (collapse a) (collapse b) (collapse c)) =
        payment U (fun a b c => f (cellLabel S a) (cellLabel S b) (cellLabel S c)) -
          2 * k * f none none none := by
    rw [← push_payment,expand_push hm R ha hc hd
      (fun h => cellReduction_zero U S k (hz h))]
    exact cellReduction_payment U S k f
  refine ⟨?_,hp⟩
  apply transport_weights hu (count_contraction S hs) hp _
    (expand_nonneg (cellReduction_nonneg hu hw)) (expand_swap23 ha) (expand_swap12 hc)
    (fun a b => (expand_repeat R b a).2.2)
  · rintro (i|i) (j|j) hh <;> simp [collapse] at hh
    · exact expand_twin R i j
    · subst j
      intros
      rfl
  · rintro (i|i) (j|j) <;> simp [collapse]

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
  let m := S.card - 1
  have hs : S.card = m + 1 := by unfold m; omega
  obtain ⟨ht,hp⟩ := contract_weights hu S hs (by omega) (by simpa using hm) (by omega)
  refine ⟨Fin m ⊕ {v // v ∉ S},inferInstance,inferInstance,collapse,
    expand m (cellReduction U S 1),ht,?_,?_,?_⟩
  · rintro (_|b)
    · exact ⟨.inl ⟨0,by omega⟩,rfl⟩
    exact ⟨.inr b,rfl⟩
  · intro q
    simpa using count_contraction S hs q
  intro f
  simpa using hp f

/-- Contraction preserves each projected edge in the complement of the shore.
This identity includes triples with a third vertex on the shore. -/
theorem contract_outside {U : V → V → V → ℝ} (hu : TripleWeights U)
    (S : Finset V) {m k : ℕ} (hs : S.card = m + k) (hm : 2 ≤ m)
    (hw : 2 * (k:ℝ) ≤ tripleMass U S)
    (hz : m = 2 → tripleMass U S = 2 * (k:ℝ))
    (a b : {v // v ∉ S}) :
    used (expand m (cellReduction U S k)) (.inr a) (.inr b) = used U a b := by
  have h := (contract_weights hu S hs hm hw hz).2
    (fun x y _ => if x = some a ∧ y = some b then 1 else 0)
  have hc (x : Fin m ⊕ {v // v ∉ S}) (z : {v // v ∉ S}) :
      collapse x = some z ↔ x = .inr z := by cases x <;> simp [collapse]
  simpa [payment,used,hc,ite_and,ite_mul,sum_ite_irrel] using h

/-- Two markers replace a tight shore and preserve the edges in its complement.
Each marker receives half the boundary weight at each vertex of the complement. -/
theorem shrink_tight_triples {U : V → V → V → ℝ} (hu : TripleWeights U)
    (S : Finset V) (hS : 3 ≤ S.card) (hcomp : 2 ≤ Sᶜ.card)
    (hm : tripleMass U S = 2 * ((S.card : ℝ) - 2)) :
    ∃ T : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) →
        (Fin 2 ⊕ {v // v ∉ S}) → ℝ,
      TripleWeights T ∧
      4 ≤ Fintype.card (Fin 2 ⊕ {v // v ∉ S}) ∧
      Fintype.card (Fin 2 ⊕ {v // v ∉ S}) < Fintype.card V ∧
      (∀ a b : {v // v ∉ S}, used T (.inr a) (.inr b) = used U a b) ∧
      (∀ (i : Fin 2) (b : {v // v ∉ S}),
        used T (.inl i) (.inr b) = (∑ a ∈ S, used U a b) / 2) ∧
      used T (.inl 0) (.inl 1) = 2 - cutWeight (used U) S / 2 := by
  let B := {v // v ∉ S}
  let W := Fin 2 ⊕ B
  let k := S.card - 2
  let R := cellReduction U S k
  let T := expand 2 R
  have ht : S.card = 2 + k := by dsimp [k]; omega
  have hm' : tripleMass U S = 2 * (k : ℝ) := by
    unfold k
    rw [Nat.cast_sub (show 2 ≤ S.card by omega),Nat.cast_ofNat,hm]
  have hu' : TripleWeights T :=
    (contract_weights hu S ht le_rfl hm'.ge (fun _ => hm')).1
  have hout (a b : B) : used T (.inr a) (.inr b) = used U a b :=
    contract_outside hu S ht le_rfl hm'.ge (fun _ => hm') a b
  have hc : Fintype.card W = 2 + (Fintype.card V - S.card) := by
    simp [W, B, Fintype.card_subtype_compl]
  rw [card_compl] at hcomp
  have hsame (b : B) : used T (.inl 0) (.inr b) = used T (.inl 1) (.inr b) := by
    unfold used
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_two]
    have hd (i : Fin 2) : T (.inl i) (.inr b) (.inl i) = 0 := by
      rw [hu'.centers,hu'.diag]
    have hsym : T (.inl 0) (.inr b) (.inl 1) = T (.inl 1) (.inr b) (.inl 0) := by
      rw [hu'.arms,hu'.centers,hu'.arms (.inl 1)]
    rw [hd,hd,hsym,zero_add,add_zero]
    congr 1
    exact sum_congr rfl fun x _ => expand_twin R _ _ _ _ (by simp) (by simp) (by simp) (by simp)
  have hhalf (i : Fin 2) (b : B) :
      used T (.inl i) (.inr b) = (∑ a ∈ S, used U a b) / 2 := by
    have h := hu'.degree (.inr b)
    rw [Fintype.sum_sum_type,Fin.sum_univ_two,hu'.symmetric _ (.inl 0),
      hu'.symmetric _ (.inl 1),hsame b] at h
    simp_rw [hout] at h
    have hv : (∑ a ∈ S, used U a b) + ∑ a : B, used U b a = 2 := by
      have hB := sum_subtype (p := fun a => a ∉ S) (F := inferInstance) Sᶜ (fun _ => mem_compl) (used U b)
      have hsym : (∑ a ∈ S, used U a b) = ∑ a ∈ S, used U b a :=
        sum_congr rfl (fun a _ => hu.symmetric a b)
      rw [hsym,← hB,sum_add_sum_compl,hu.degree]
    fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,hsame] <;> linarith
  refine ⟨T,hu',show 4 ≤ Fintype.card W by omega,
    show Fintype.card W < Fintype.card V by omega,hout,hhalf,?_⟩
  have h := hu'.degree (.inl 0)
  rw [Fintype.sum_sum_type,Fin.sum_univ_two,hu'.diagonal,zero_add] at h
  simp_rw [hhalf] at h
  rw [← sum_div] at h
  have he : (∑ b : B, ∑ a ∈ S, used U a b) = cutWeight (used U) S := by
    unfold cutWeight crossWeight
    rw [sum_comm (s := S)]
    exact (sum_subtype (p := fun b => b ∉ S) Sᶜ (fun _ => mem_compl)
      (fun b => ∑ a ∈ S, used U a b)).symm
  rw [he] at h
  linarith

#print axioms contract_weights
#print axioms shrink_triples
#print axioms contract_outside
#print axioms shrink_tight_triples
end
end FractionalCuts
