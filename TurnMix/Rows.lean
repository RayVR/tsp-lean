import TurnMix.Repairs

/-!
# Strict edge bounds and exact counts for prescribed turns

One list works for both ways to pair the two edges of one factor
with the two edges of the other, independently at each vertex.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

omit [Fintype V] in
/-- The repairs preserve all binary comparisons, including those
between edges with no common endpoint. -/
theorem assemble_pairs (hg : Quartic g) {J : Type} [Fintype J] {n : ℕ} {x : J → E → Bool}
    (t : Fin n ≃ J × Bool) (he : ∀ j, Parity g (x j))
    {F : J × Bool → Finset E} (hc : ∀ i, Connected g (color (x i.1) i.2 ∪ F i)) :
    ∃ f : Fin n → E → ℕ,
      (∀ i v, Even (∑ e ∈ star g v, f i e)) ∧
      (∀ i, Connected g (univ.filter fun e => 0 < f i e)) ∧
      (∀ i e, f i e ≤ 2) ∧ (∀ e, (∑ i, f i e) ≤ Fintype.card J + 2 * copies F e) ∧
      ∀ a b, (univ.filter fun i => Odd (f i a + f i b)).card =
        2 * (∑ j, jump (x j a) (x j b)) := by
  let w (i : J × Bool) := rowUse (x i.1) (F i) i.2
  let f (i) := w (t i)
  refine ⟨f,fun i v => rowUse_even (he (t i).1) hg _ _ v,
    fun i => ?_,fun i e => rowUse_le _ _ _ _,fun e => ?_,?_⟩
  · unfold f w
    rw [rowUse_set]
    exact hc _
  · have hu := sum_le_sum (s := univ) fun j _ => rowUse_sum (x j) (fun b => F (j,b)) e
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one,card_univ] at hu
    unfold f
    rw [t.sum_comp (fun i => w i e),Fintype.sum_prod_type,copies,Fintype.sum_prod_type]
    exact hu
  intro a b
  have hh (i) : (if Odd (f i a + f i b) then 1 else 0 : ℕ) = jump (x (t i).1 a) (x (t i).1 b) := by
    simp only [f,w,rowUse_odd,ite_not,jump]
  rw [card_filter]
  simp_rw [hh]
  rw [t.sum_comp (fun i => jump (x i.1 a) (x i.1 b)),Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_bool,smul_eq_mul,← mul_sum]


omit [Fintype V] in
theorem assemble_turns (hg : Quartic g) {J : Type} [Fintype J] {m : ℕ} {x : J → E → Bool}
    (hJ : Fintype.card J = 1200*m) (he : ∀ j, Parity g (x j))
    (ht : ∀ v a b, a ∈ star g v → b ∈ star g v → a ∈ X → b ∉ X →
      (∑ j, jump (x j a) (x j b)) = 800*m)
    {F : J × Bool → Finset E} (hc' : ∀ i, Connected g (color (x i.1) i.2 ∪ F i))
    (hb : ∀ e, copies F e ≤ 199*m) :
    ∃ f : Fin (3*(800*m)) → E → ℕ,
      (∀ i v, Even (∑ e ∈ star g v, f i e)) ∧
      (∀ i, Connected g (univ.filter fun e => 0 < f i e)) ∧
      (∀ i e, f i e ≤ 2) ∧ (∀ e, (∑ i, f i e) ≤ 1598*m) ∧
      ∀ v a b, a ∈ star g v → b ∈ star g v → ¬ (a ∈ X ↔ b ∈ X) →
        (univ.filter fun i => Odd (f i a + f i b)).card = 1600*m := by
  let t : Fin (3*(800*m)) ≃ J × Bool :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_prod,hJ,Fintype.card_bool]; ring)
  obtain ⟨f,h₁,h₂,h₃,h₄,h₅⟩ := assemble_pairs hg t he hc'
  refine ⟨f,h₁,h₂,h₃,fun e => (h₄ e).trans ?_,?_⟩
  · have := hb e
    omega
  intro v a b ha hb' hd
  have heq : ∑ j, jump (x j a) (x j b) = 800*m := by
    by_cases h : a ∈ X
    · exact ht v a b ha hb' h (fun k => hd (iff_of_true h k))
    have hk : b ∈ X := by tauto
    have hw (j) : jump (x j a) (x j b) = jump (x j b) (x j a) := by simp [jump,eq_comm]
    simp_rw [hw]
    exact ht v b a hb' ha hk h
  rw [h₅,heq]
  omega

/-- Each walk traverses an edge at most twice. Each turn across
the two specified factors has odd total use in exactly two thirds
of the walks. Each edge has mean use at most 799/1200. -/
theorem factor_turn_walks [Nonempty V] (hg : Quartic g) (hc : ∃ k, Proper g k)
    (hw : Ten.CutBound g) (hG : Girth g 6) (hX : Two g X) :
    let m := (allCycles g).card * Fintype.card (Coloring g)
    0 < m ∧ ∃ f : Fin (3*(800*m)) → E → ℕ,
      (∀ i v, Even (∑ e ∈ star g v, f i e)) ∧
      (∀ i, Connected g (univ.filter fun e => 0 < f i e)) ∧
      (∀ i e, f i e ≤ 2) ∧ (∀ e, (∑ i, f i e) ≤ 1598*m) ∧
      ∀ v a b, a ∈ star g v → b ∈ star g v → ¬ (a ∈ X ↔ b ∈ X) →
        (univ.filter fun i => Odd (f i a + f i b)).card = 1600*m := by
  intro m
  letI : Nonempty (Coloring g) := ⟨⟨hc.choose,hc.choose_spec⟩⟩
  obtain ⟨J,_,S,_,rfl,hm,hJ,he,ht,hp⟩ := turn_list hg hw hG hX
  obtain ⟨F,hc',hb⟩ := turn_repairs hg hp
  exact ⟨hm,assemble_turns hg hJ (fun j => membership_parity (he j)) ht hc' hb⟩

#print axioms factor_turn_walks

end
end RailBridge.FactorSwap
