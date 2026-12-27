import TurnMix.Rows
import TripleLines.Tours

/-!
# A common list for all turns

Use the six factors twice. The rank inequality packs disjoint
repairs and protects the edges of a specified set.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

omit [Fintype V] in
private theorem incident_ne (hk : Proper g k) {v : V} {a b : E}
    (ha : a ∈ star g v) (hb : b ∈ star g v) (he : a ≠ b) : k a ≠ k b := by
  intro h
  exact he (card_le_one.mp (hk.star v (k b)).le _
    (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,ha⟩) _
    (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,hb⟩))

private theorem pattern_diff (a b : Fin 4) (h : a ≠ b) :
    ∑ j : Fin 3, jump (pattern j.succ a) (pattern j.succ b) = 2 := by
  rw [Fin.sum_univ_three]
  revert a b
  decide

/-- All turns have the same odd count in the same list.
The edges of the designated set need no repair. -/
def TwelveTurns (g : E → V × V) (Z : Finset E) : Prop :=
  ∃ f : Fin 12 → E → ℕ,
      (∀ i v, Even (∑ e ∈ star g v, f i e)) ∧
      (∀ i, Connected g (univ.filter fun e => 0 < f i e)) ∧
      (∀ i e, f i e ≤ 2) ∧ (∀ e, (∑ i, f i e) ≤ if e ∈ Z then 6 else 8) ∧
      ∀ v a b, a ∈ star g v → b ∈ star g v → a ≠ b →
        (univ.filter fun i => Odd (f i a + f i b)).card = 8

omit [Fintype V] in
theorem twelve_turns (hg : Quartic g) (hk : Proper g k)
    (hr : ∀ P : Finset E, 2 * (∑ i : Fin 3 × Bool,
      repairRank g (color (cut k i.1) i.2) P) ≤ (P \ Z).card) :
    TwelveTurns g Z := by
  let x := fun j : Bool × Fin 3 => cut k j.2
  let z := fun e => if e ∈ Z then 0 else 1
  have h (P : Finset E) : (∑ j : (Bool × Fin 3) × Bool,
      repairRank g (color (x j.1) j.2) P) ≤ ∑ e ∈ P, z e := by
    have he : (∑ e ∈ P, z e) = (P \ Z).card := by
      rw [show P \ Z = P.filter (· ∉ Z) by ext; simp,card_filter]
      simp [z,ite_not]
    rw [he,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [x,sum_const,card_univ,Fintype.card_bool,smul_eq_mul]
    simpa only [Fintype.sum_prod_type] using hr P
  obtain ⟨F,hc,hu⟩ := repair_pack (g := fun _ : (Bool × Fin 3) × Bool => g)
    (S := fun j => color (x j.1) j.2) (b := z) (fun _ => connected_of_four_cuts hg.cuts) h
  let t : Fin 12 ≃ (Bool × Fin 3) × Bool := Fintype.equivOfCardEq (by simp)
  obtain ⟨f,he,hc',hu',hb,ht⟩ := FactorSwap.assemble_pairs (x := x) hg t
    (fun j => hk.parity j.2) hc
  refine ⟨f,he,hc',hu',fun e => (hb e).trans ?_,?_⟩
  · have hh : copies F e ≤ z e := hu e
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    unfold z at hh
    split_ifs at * <;> omega
  intro v a b ha hb' hn
  rw [ht,Fintype.sum_prod_type]
  simp only [x,cut,pattern_diff _ _ (incident_ne hk ha hb' hn),sum_const,
    card_univ,Fintype.card_bool,smul_eq_mul]

/-- The rank reserve for the three splits gives twelve walks.
Each vertex can use all its turns in the quota test. -/
theorem reserve_turns [Nonempty V] (hg : Quartic g) (hk : Proper g k)
    (ht : Reserve g k) (hz : Z.card ≤ 4) : TwelveTurns g Z := by
  apply twelve_turns hg hk
  intro P
  have hh := (ht.rows hg hk).rank P
  have := card_sdiff_add_card_inter P Z
  have := (card_le_card (inter_subset_right (s₁ := P) (s₂ := Z))).trans hz
  dsimp only at hh
  omega

#print axioms twelve_turns
#print axioms reserve_turns

end
end RailBridge.SixBlock
