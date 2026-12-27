import FactorContacts.LabelRank
import FactorSwaps.SmallRows

/-!
# The total number of components in the six rows

A component either has a label in a large part or pays its full cost
from the weights on the vertices outside all large parts.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}

def rowCount (g : E → V × V) (D : Finset E) (k : E → Fin 4) :=
  ∑ i, (clusters g (factor k i ∪ D) univ).parts.card

private theorem one_row {i : Duo} {w : V → ℕ}
    (hw : ∀ A : Finset V, A.Nonempty → Closed g (factor k i) A → 80 ≤ ∑ v ∈ A, w v)
    (L : Finset V) (D : Finset E) :
    80 * (clusters g (factor k i ∪ D) univ).parts.card ≤
      80 * (L.image (labels g D k i)).card +
      ∑ v, if i ∈ missed g D k L v then w v else 0 := by
  let P := clusters g (factor k i ∪ D) univ
  let C := L.image (labels g D k i)
  have hs : C ⊆ P.parts := by
    intro A ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    exact cell_mem _ _ _
  have hA (A) (ha : A ∈ P.parts) :
      80 ≤ (if A ∈ C then 80 else 0) +
        ∑ v ∈ A, if i ∈ missed g D k L v then w v else 0 := by
    split
    · omega
    next hn =>
      have hd : Disjoint A L := disjoint_left.mpr fun v hv hv' =>
        hn (mem_image.mpr ⟨v,hv',P.part_eq_of_mem ha hv⟩)
      have hi (v) (hv : v ∈ A) : i ∈ missed g D k L v := by
        have he : labels g D k i v = A := P.part_eq_of_mem ha hv
        exact mem_filter.mpr ⟨mem_univ _,by rwa [he]⟩
      rw [zero_add]
      refine (hw A (P.nonempty_of_mem_parts ha) ((part_closed ha).restrict subset_union_left)).trans_eq ?_
      exact sum_congr rfl fun v hv => (if_pos (hi v hv)).symm
  have hh := sum_le_sum hA
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm P.parts.card,mul_comm C.card] at hh
  unfold P at hh
  rw [sum_parts] at hh
  exact hh

theorem weighted_rows (g : E → V × V) (D : Finset E) (k : E → Fin 4) (w : Duo → V → ℕ)
    (hw : ∀ (i : Duo) (A : Finset V), A.Nonempty → Closed g (factor k i) A →
      80 ≤ ∑ v ∈ A, w i v) :
    80 * rowCount g D k ≤ 80 * metCount g D k +
      ∑ v ∈ (large g D)ᶜ, ∑ i ∈ missed g D k (large g D) v, w i v := by
  have hh := sum_le_sum (s := univ) fun i _ => one_row (hw i) (large g D) D
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_comm (s := univ) (t := univ)] at hh
  refine hh.trans_eq (congrArg (80 * metCount g D k + ·) ?_)
  simp_rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  refine (sum_subset (subset_univ _) ?_).symm
  intro v _ hv
  have h : v ∈ large g D := not_not.mp (mt mem_compl.mpr hv)
  exact sum_eq_zero fun i hi =>
    False.elim (disjoint_left.mp (mem_filter.mp hi).2 (mem_cell _ _ v) h)

def LongFactors (g : E → V × V) (k : E → Fin 4) : Prop :=
  ∀ (i : Duo) (A : Finset V), A.Nonempty → Closed g (factor k i) A → 10 ≤ A.card

theorem ten_rows (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (h10 : LongFactors g k) (D : Finset E) :
    80 * rowCount g D k ≤ 240 * largeCount g D + 240 + 54 * (large g D)ᶜ.card := by
  have ht := weighted_rows g D k (fun _ _ => 8) (by
    intro i A ha hc
    rw [sum_const,smul_eq_mul]
    have := h10 i A ha hc
    omega)
  simp only [sum_const,smul_eq_mul,← sum_mul] at ht
  have hv := sum_le_sum (s := (large g D)ᶜ) fun v hv =>
    vertex_fee hg hp (mem_compl.mp hv) D
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul] at hv
  have hc := label_rank hg hp hl h8 D
  omega

#print axioms ten_rows

end
end RailBridge.FactorSwap
