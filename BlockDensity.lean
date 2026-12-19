import FourBlockRatio

/-!
# Internal edge counts of a possible obstruction

The graph on the children has 2n − 2 edges.
A proper set of s children with s ≥ 2 has at most 2s − 3 internal edges.
The four children incident to the root are distinct.
-/
namespace CutParityLaw

open Finset

noncomputable section

variable {I B : Type} [Fintype I] [Fintype B] {u : Fin 4 → I × Fin 4}
    {e : B → (I × Fin 4) × (I × Fin 4)}

theorem Obstruction.edge_count (h : Obstruction u e) :
    Fintype.card B + 2 = 2 * Fintype.card I := by
  have hcard := Fintype.card_congr (Equiv.ofBijective _ h.incidence)
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at hcard
  omega

theorem Obstruction.six_cut (h : Obstruction u e) (f : I → Bool)
    (hf : 2 ≤ (univ.filter fun i => f i = true).card) (hp : ∃ i, f i = false) :
    6 ≤ outlet (lower e) (Prod.fst ∘ u) f := by
  classical
  let S := univ.filter fun i => f i = true
  have he := outlet_add_internal h.incidence S
  have hx (i) : decide (i ∈ S) = f i := by simp [S]
  change outlet _ _ (fun i => decide (i ∈ S)) + _ = _ at he
  rw [funext hx] at he
  have ht := h.strict f hf hp
  omega

theorem Obstruction.sparse [DecidableEq I] (h : Obstruction u e) (S : Finset I)
    (hs : 2 ≤ S.card) (hp : S ≠ univ) :
    (univ.filter fun b => (e b).1.1 ∈ S ∧ (e b).2.1 ∈ S).card + 3 ≤ 2 * S.card := by
  have he := outlet_add_internal h.incidence S
  change outlet _ _ (fun i => decide (i ∈ S)) + _ = _ at he
  have ht := h.six_cut (fun i => decide (i ∈ S)) (by simpa) (by
    by_contra! hn
    apply hp
    ext i
    simpa using hn i)
  omega

theorem Obstruction.root_simple (h : Obstruction u e) :
    Function.Injective (Prod.fst ∘ u) := by
  classical
  intro j k he
  by_contra hn
  let i := (u j).1
  let f (v : I) := decide (v = i)
  have ht := h.regular.single i f (by simp [f])
  have ha : 2 ≤ (univ.filter fun v => (!f v) = true).card := by
    have heq : (univ.filter fun v => (!f v) = true) = univ.erase i := by
      ext v; simp [f]
    rw [heq,card_erase_of_mem (mem_univ _),card_univ]
    have := h.five_children
    omega
  have hb := h.six_cut (fun v => !f v) ha ⟨i,by simp [f]⟩
  have hx : crossing (lower e) (fun _ => 1) (fun v => !f v) =
      crossing (lower e) (fun _ => 1) f := by simp [crossing]
  have hy : (∑ l, (f ((Prod.fst ∘ u) l)).toNat) +
      (∑ l, (!f ((Prod.fst ∘ u) l)).toNat) = 4 := by
    rw [← sum_add_distrib]
    have hh (z : Bool) : z.toNat + (!z).toNat = 1 := by cases z <;> rfl
    simp [hh]
  have hz : 2 ≤ ∑ l, (f ((Prod.fst ∘ u) l)).toNat := by
    calc
      2 = ∑ l ∈ ({j,k} : Finset (Fin 4)), (f ((Prod.fst ∘ u) l)).toNat := by
        rw [sum_pair hn,← he]
        simp [f,i]
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  rw [outlet,hx] at hb
  rw [outlet] at ht
  omega

#print axioms Obstruction.edge_count
#print axioms Obstruction.six_cut
#print axioms Obstruction.sparse
#print axioms Obstruction.root_simple

end
end CutParityLaw
