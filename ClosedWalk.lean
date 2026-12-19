import ClosedMean
import PinIncidence
import ShoreTour

/-!
# Replacement of all vertices of a closed graph

The graph between the children uses all four ports at each child.
Its parity law supplies the boundary patterns of the children.
-/
namespace CutParityLaw

open Finset

noncomputable section


open RailBridge

variable {I B Ω : Type} [Fintype I] [Fintype B] [Fintype Ω]
    {V E : I → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    {e : B → (I × Fin 4) × (I × Fin 4)}
    {μ : Ω → ℝ} {t : Ω → I → Pattern} {S : Ω → Finset B}

private theorem bit_to_nat {q : Bool} {n : ℕ} (h : q = true ↔ Odd n) :
    q.toNat = n % 2 := by
  rw [Nat.odd_iff] at h
  cases q <;> simp at h ⊢ <;> omega

theorem closed_walk
    (hu : ∀ d : I × Fin 4 → ℕ, (∑ i, ∑ j, d (i,j)) =
      ∑ b, (d (e b).2 + d (e b).1))
    (hr : ParityRepairLaw (lower e) S μ)
    (ho : ∀ i, ∃ w, Projects μ (fun x => t x i) w ∧
      Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2/3)
    (ht : ∀ x b, (parity (t x (e b).1.1) (e b).1.2 = true ↔ b ∈ S x) ∧
      (parity (t x (e b).2.1) (e b).2.2 = true ↔ b ∈ S x))
    (hs : ∀ i, Shore (g i) (a i))
    (c : (Σ i, E i) ⊕ B → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ m, Connected (join g a e) (univ.filter fun d => 0 < m d) ∧
      (∀ z, Even (crossing (join g a e) m z)) ∧ price c m ≤ 2/3 * ∑ b, c b := by
  classical
  let d (i : I) (j : E i) := c (.inl ⟨i,j⟩)
  let l (b : B) := c (.inr b)
  choose y hy hcost using fun i => hs i (d i) (fun j => hc _)
  let f (x : Ω) := ∑ i, price (d i) (y i (t x i))
  obtain ⟨x,n,hconn,hp,hle⟩ := repair_choice hr f l (fun b => hc _)
  have ht' (b) :
      (parity (t x (e b).1.1) (e b).1.2).toNat = n b % 2 ∧
      (parity (t x (e b).2.1) (e b).2.2).toNat = n b % 2 :=
    ⟨bit_to_nat ((ht x b).1.trans (hp b).symm),bit_to_nat ((ht x b).2.trans (hp b).symm)⟩
  have he (z : I × Fin 4 → Bool) :
      Even ((∑ i, pins (t x i) (fun j => z (i,j))) + (crossing e n z + 0)) := by
    rw [add_zero]
    let v (p : I × Fin 4) := if z p then (parity (t x p.1) p.2).toNat else 0
    change Even ((∑ i, ∑ j, v (i,j)) + crossing e n z)
    rw [hu v]
    exact internal_balance (e := e) (t x) n ht' z
  obtain ⟨h₁,h₂⟩ := join_walk (fun i => hy i (t x i)) hconn (fun _ => 0) he
  refine ⟨_,h₁,fun z => h₂ z,?_⟩
  rw [price,Fintype.sum_sum_type,Fintype.sum_sigma]
  change f x + price l n ≤ _
  refine hle.trans ?_
  rw [Fintype.sum_sum_type c,Fintype.sum_sigma,mul_add]
  apply add_le_add _ le_rfl
  unfold f
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  obtain ⟨w,hw,hvalid⟩ := ho i
  rw [← hw.mean_eq (fun q => price (d i) (y i q))]
  rw [← mul_sum]
  exact mean_le hvalid (hcost i)

open TSPRealTours FractionalCuts

theorem closed_tour {U : Type} [Fintype U] [DecidableEq U] [Nontrivial U]
    (hu : ∀ d : I × Fin 4 → ℕ, (∑ i, ∑ j, d (i,j)) =
      ∑ b, (d (e b).2 + d (e b).1))
    (hr : ParityRepairLaw (lower e) S μ)
    (ho : ∀ i, ∃ w, Projects μ (fun x => t x i) w ∧
      Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2/3)
    (ht : ∀ x b, (parity (t x (e b).1.1) (e b).1.2 = true ↔ b ∈ S x) ∧
      (parity (t x (e b).2.1) (e b).2.2 = true ↔ b ∈ S x))
    (hs : ∀ i, Shore (g i) (a i))
    (b : (Σ i, V i) → U) (hb : Function.Surjective b) (r : U)
    (c : U → U → ℝ) (hsym : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0) (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3) *
      objective c (graphPoint 4 (fun d =>
        (b (join g a e d).1,b (join g a e d).2))) := by
  have hn (i j) : 0 ≤ c i j := by
    have h := htri i j i
    rw [hz,hsym j i] at h
    linarith
  obtain ⟨m,hc,he,hprice⟩ := closed_walk hu hr ho ht hs
    (fun d => c (b (join g a e d).1) (b (join g a e d).2)) (fun d => hn _ _)
  obtain ⟨l,hl,hcost⟩ := copies_tour (join g a e) m hc he b hb r
  refine ⟨l,hl,(hcost c hsym hz htri).trans (hprice.trans_eq ?_)⟩
  rw [graphPoint_cost _ _ c hsym]
  push_cast
  ring

#print axioms closed_walk
#print axioms closed_tour

end
end CutParityLaw
