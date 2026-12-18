import NeutralStep
import ShortDirection
import NextCell
import ActiveTips
import TipDirections
import NeutralTerminals
import UpperResidues

/-!
# Four terminal shores at the largest split count

An error budget below one leaves only multiples of the denominator
in cells of degree at most two. A short step at a terminal shore then
forces a branch. Each branch uses at least two terminal directions.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}
variable {r : V} {L : Multiset (Finset V)} {k : ℕ} {q : V → ℕ}

private theorem small_cell_zero (hu : TripleWeights U) (hk : 0 < k)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hL : 0 < L.card)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hz : weigh U (triError k q (lengthSum L)) + totalSpare U L < 1)
    {B : Finset V} (hB : B ∈ splitCells L) (hd : (cellDirs L B).card ≤ 2) :
    (B.filter fun i => ¬ k ∣ q i).card = 0 := by
  have hs : ∀ S ∈ L, large S := fun _ hS => (hm _ hS).1
  have hb := node_charge hu hk (length_symm L) he
    (fun _ hi _ hj => splitCells_inside_zero hB hi hj) rfl
    (cellDirs_nonempty hm hL hB)
    (fun _ h => splitSide_large hs (mem_cellDirs.mp h).1)
    (fun _ h => (mem_cellDirs.mp h).2.1)
    (fun _ h _ h' => cellDirs_pairwise_disjoint hl hB h h')
    (cellDirs_cover hB)
    (fun _ hi _ _ h => cellDirs_length_identity hB hi (fun A hA h' => h A hA h'.1 h'.2))
  rw [if_neg (show ¬ 3 ≤ (cellDirs L B).card by omega),add_zero] at hb
  have hmed : weigh U (medianError k q (lengthSum L) B) ≤
      weigh U (triError k q (lengthSum L)) := by
    apply weigh_le hu
    intro a b c
    unfold medianError
    split
    · exact le_rfl
    · exact triError_nonneg _ _ _ _ _ _
  have h := hb.trans_lt ((add_le_add hmed (cell_slack_bound hu hs B)).trans_lt hz)
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast h))

private theorem four_tip_count (hu : TripleWeights U) (hk : 0 < k)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hL : 0 < L.card) (hmul : ∀ S, L.count S < k)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hz : weigh U (triError k q (lengthSum L)) + totalSpare U L < 1)
    (ht : (terminalSides L).card = 4)
    (hn : ∀ A, terminalSide L A → ∀ i ∈ A, k ∣ q i) :
    (univ.filter fun i => ¬ k ∣ q i).card ≤ 2 := by
  have hs : ∀ S ∈ L, large S := fun _ hS => (hm _ hS).1
  have htwo (P) (hP : P ∈ splitSides L) (hpt : P ∉ terminalSides L) :
      2 ≤ (terminalSidesInside L P).card := by
    by_contra! hfew
    obtain ⟨T,C,hT,hC,htc,_,hmin⟩ := sparse_nonterminal_chain hm hl hP hpt hfew
    obtain ⟨hB,hd,htd⟩ := next_cell hL hl hT hC htc hmin
    have hzero := small_cell_zero hu hk hm hl hL he hz hB hd
    have ht' := mem_terminalSides.mp hT
    refine neutral_step hu hk L hs q he hz T C ht'.1 hC htc (hn T ht') ?_ ?_
    · intro i hi
      by_contra hnq
      have hpos := card_pos.mpr (show ((C \ T).filter fun i => ¬ k ∣ q i).Nonempty from
        ⟨i,mem_filter.mpr ⟨hi,hnq⟩⟩)
      omega
    · intro i hi w hw
      rw [length_symm L i w]
      exact short_direction hm hmul hB htd hT w hw i hi
  have hcell (B : Finset V) (hB : B ∈ splitCells L) :
      (B.filter fun i => ¬ k ∣ q i).card ≤ (cellDirs L B).card - 2 := by
    by_cases hd : (cellDirs L B).card ≤ 2
    · rw [small_cell_zero hu hk hm hl hL he hz hB hd]
      exact Nat.zero_le _
    have hcount := tip_directions_bound hm hl hB htwo
    obtain ⟨A,ha,C,hc,hne⟩ := one_lt_card.mp
      (show 1 < (cellDirs L B ∩ terminalSides L).card by omega)
    obtain ⟨w,hw⟩ := splitCells_nonempty hB
    have hleg (T) (hT : T ∈ cellDirs L B ∩ terminalSides L) (i) (hi : i ∈ T) :
        ¬ k ∣ lengthSum L w i + q i := by
      obtain ⟨hd,ht⟩ := mem_inter.mp hT
      obtain ⟨hpos,hlt⟩ := short_direction hm hmul hB hd ht w hw i hi
      exact fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hpos
        ((Nat.dvd_add_left (hn T (mem_terminalSides.mp ht) i hi)).mp h))
    have hcost := two_tips_charge hu hk q hs hl he hB hw
      (mem_inter.mp ha).1 (mem_inter.mp hc).1 hne
      (filter_subset (fun i => ¬ k ∣ q i) B) (by
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · rcases mem_union.mp hi with h | h
          · obtain ⟨hi,hq⟩ := mem_filter.mp h
            rwa [splitCells_inside_zero hB hw hi,zero_add]
          · exact hleg A ha i h
        · exact hleg C hc i hi)
    have hlt : 3 * ((B.filter fun i => ¬ k ∣ q i).card : ℝ) + 4 <
        2 * (cellDirs L B).card + 3 := by linarith only [hz,hcost]
    have hlt' : 3 * (B.filter fun i => ¬ k ∣ q i).card + 4 <
        2 * (cellDirs L B).card + 3 := by exact_mod_cast hlt
    omega
  have hsum := sum_le_sum hcell
  change _ ≤ branchExcess L at hsum
  have hbound := branch_count hm hl hL
  have hreal := cell_filter_sum L (fun i => ¬ k ∣ q i)
  have heq : (∑ B ∈ splitCells L, (B.filter fun i => ¬ k ∣ q i).card) =
      (univ.filter fun i => ¬ k ∣ q i).card := by exact_mod_cast hreal
  rw [heq] at hsum
  omega


/-- A reduced split system must leave at least two units below three times the gap. -/
theorem strict_split_bound (hu : TripleWeights U) (hk : 2 ≤ k)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hmul : ∀ S, L.count S < k)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (g : ℕ) (hg : g < k)
    (hgap : L.card + (∑ i, q i) + g = k * ((L.card + ∑ i, q i) ⌈/⌉ k))
    (hrem : 5*k < L.card + ∑ i, q i % k)
    (hsmall : L.card < 3*g)
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ)) :
    L.card + 2 ≤ 3*g := by
  by_contra! h
  have h1 : L.card + 1 = 3*g := by omega
  obtain ⟨_,hr,_,_,hx,_,ht⟩ :=
    top_split_ceiling hu hk r L q hm hl he g hg hgap hrem (by omega) hsmall hbad
  have ht' := ht h1
  have hp : 0 < k := by omega
  have hz : weigh U (triError k q (lengthSum L)) + totalSpare U L < 1 := by
    have hbudget := triangle_budget hu hp q L he hbad
    have hgap' : k * ((L.card + ∑ i, q i) ⌈/⌉ k) - (L.card + ∑ i, q i) = g := by omega
    rw [hgap'] at hbudget
    have heq : (L.card:ℝ)+1 = 3*g := by exact_mod_cast h1
    linarith only [heq,hbudget]
  obtain ⟨hn,hcost⟩ := neutral_terminals hu hk r q L hm he ht' hz
  have hfour : (terminalSides L).card = 4 := by
    by_contra hne
    have ht5 : (5:ℝ) ≤ (terminalSides L).card := by
      exact_mod_cast (show 5 ≤ (terminalSides L).card by omega)
    have heq : (L.card:ℝ)+1 = 3*g := by exact_mod_cast h1
    have hr' : (∑ i, (residueCharge k (q i) : ℝ)) + 3*k = L.card + (g:ℝ) := by
      exact_mod_cast hr
    have hbudget := mul_lt_mul_of_pos_left hz (by positivity : 0 < (k:ℝ)+1)
    have hterm := mul_le_mul_of_nonneg_left ht5 (by positivity : 0 ≤ 2*(k:ℝ))
    linarith only [hcost,heq,hr',hbudget,hterm]
  have hbound := four_tip_count hu hp hm hl (by omega) hmul he hz hfour hn
  omega

#print axioms strict_split_bound

end
end HalfCuts
