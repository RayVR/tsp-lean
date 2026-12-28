import SquareSwitch.Weights

/-!
# Repair charges on a single switch

On a long switch the two opposite lists of exits are disjoint.
On a square one list is empty. If a square has a free edge,
the open option pays each exit charge through a rank decrease.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {k : ℕ} {u w : E → ℕ} {i : I} {P : Finset E}

variable [Fintype V] {f h : V → V} {A : Finset I}

theorem Rates.edge_bound (hr : s.Rates k u w) (hf : Labels g (s.row A) P f) (i : I) :
    s.feeSum (changes g f) w i ≤ s.feeSum P (allowance k u) i := by
  refine le_trans (sum_le_sum fun e _ => hr.share e) ?_
  exact sum_le_sum_of_subset (inter_subset_inter (hf.paid.trans sdiff_subset) Subset.rfl)

private theorem direct_bound (hi : s.Direct k u w i) (hf : Labels g (s.row A) P f)
    (hh : Labels g (s.row (A ∆ {i})) P h) :
    2 * (s.feeSum (changes g f) w i + s.feeSum (changes g h) w i) ≤
      s.feeSum P (allowance k u) i := by
  have hd : Disjoint (changes g f ∩ s.tile i) (changes g h ∩ s.tile i) := by
    refine disjoint_left.mpr fun e he hz => ?_
    obtain ⟨hy,ht⟩ := mem_inter.mp he
    have hj := s.in_other ht (mem_sdiff.mp (hf.paid hy)).2
    exact (mem_sdiff.mp (hh.paid (mem_inter.mp hz).1)).2 (mem_inter.mp hj).2
  have hs : (changes g f ∩ s.tile i) ∪ (changes g h ∩ s.tile i) ⊆ P ∩ s.tile i :=
    union_subset (inter_subset_inter (hf.paid.trans sdiff_subset) Subset.rfl)
      (inter_subset_inter (hh.paid.trans sdiff_subset) Subset.rfl)
  unfold feeSum
  rw [← sum_union hd,mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset hs)
  exact fun e he => hi e (mem_inter.mp (hs he)).2

private theorem pair_bound (hf : Labels g (s.row A) P f)
    (hp : ∀ B, 2 * (∑ e ∈ s.active B i, w e) ≤ ∑ e ∈ s.tile i, allowance k u e) :
    2 * s.feeSum (changes g f) w i ≤ ∑ e ∈ s.tile i, allowance k u e := by
  refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset ?_)) (hp (A ∆ {i}))
  intro e he
  obtain ⟨hy,ht⟩ := mem_inter.mp he
  exact s.in_other ht (mem_sdiff.mp (hf.paid hy)).2

theorem Rates.paired_bound [Fintype I] (hr : s.Rates k u w) (hg : Quartic g)
    (hi : i ∈ s.paired k u w P) (hf : Labels g (s.row A) P f)
    (hh : Labels g (s.row (A ∆ {i})) P h) :
    2 * (s.feeSum (changes g f) w i + s.feeSum (changes g h) w i) ≤
      s.feeSum P (allowance k u) i := by
  by_cases hd : s.Direct k u w i
  · exact direct_bound hd hf hh
  obtain ⟨hq,hp⟩ := (hr.local_bound i).resolve_left hd
  have hfull := (mem_paired.mp hi).resolve_left hd
  have hx := s.exclusive hq hg hf hh
  unfold feeSum
  rw [inter_eq_right.mpr hfull]
  unfold event at hx
  by_cases ht : (changes g f ∩ s.tile i).Nonempty
  · have hn : ¬ (changes g h ∩ s.tile i).Nonempty := by
      intro he
      simp [ht,he] at hx
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,add_zero]
    exact pair_bound hf hp
  rw [not_nonempty_iff_eq_empty.mp ht,sum_empty,zero_add]
  exact pair_bound hh hp

theorem Rates.open_bound [Fintype I] (hr : s.Rates k u w) (hg : Quartic g)
    (hi : i ∉ s.paired k u w P)
    (hf : Labels g (s.row (A ∆ s.offset P)) P f)
    (hh : Labels g (s.row (insert i A ∆ s.offset P)) P h) :
    s.feeSum (changes g f) w i +
      6*k * count (repairRank g (s.row (insert i A ∆ s.offset P)) P) ≤
      6*k * count (repairRank g (s.row (A ∆ s.offset P)) P) := by
  obtain ⟨hq,hn⟩ := hr.partial_square hi
  have hs := Nat.mul_le_mul_left (6*k) (s.save (A := A) hq hg hn hf hh)
  rw [mul_add] at hs
  refine le_trans (Nat.add_le_add_right ?_ _) hs
  have hu := sum_le_sum (s := changes g f ∩ s.tile i) (fun e _ => hr.mixed e)
  rw [sum_const,smul_eq_mul,s.local_count hg hf i hq] at hu
  exact hu.trans_eq (by ring)

end Switches

end
end RailBridge.SquareSwitch
