import SquareSwitch.Weights

/-!
# A connected row from changes on squares

Start with any mixed row. Add a set of auxiliary edges to connect it.
A subset of the corresponding switches suffices to give one cycle.
No auxiliary edge is needed in this cycle.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {A B : Finset I} {i : I} {e : E}

theorem row_change (he : e ∈ s.row B) (hn : e ∉ s.row A) :
    s.idx e ∈ A ∆ B := by
  by_cases h : s.idx e ∈ A <;> by_cases k : s.idx e ∈ B <;>
    simp_all [row,color,mixed,mem_symmDiff]

variable [Fintype V] [Nonempty V] [Fintype I]

/-- A connected augmentation always contains enough switches to
connect the row using only one matching on each square. -/
theorem connect (s : Switches g I) (hg : Quartic g) (hq : ∀ i, s.Square i)
    (A : Finset I) (F : Finset E) (hc : Connected g (s.row A ∪ F)) :
    ∃ B, A ∆ B ⊆ F.image s.idx ∧ Connected g (s.row B) := by
  let M := univ.filter fun B : Finset I => A ∆ B ⊆ F.image s.idx
  have ha : A ∈ M := by simp [M]
  obtain ⟨B,hB,hmin⟩ := exists_min_image M (fun B => repairRank g (s.row B) univ) ⟨A,ha⟩
  have hb := (mem_filter.mp hB).2
  refine ⟨B,hb,?_⟩
  have hall := connected_of_four_cuts hg.cuts
  obtain ⟨f,hf⟩ := labels hall (s.row B) univ
  have sameF (e) (he : s.idx e ∈ F.image s.idx) : f (g e).1 = f (g e).2 := by
    by_contra hne
    let i := s.idx e
    have hs : B ∆ {i} ∈ M := by
      refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩
      by_cases h : j = i
      · exact h.symm ▸ he
      apply hb
      simpa [mem_symmDiff,h] using hj
    obtain ⟨h,hh⟩ := labels hall (s.row (B ∆ {i})) univ
    have ht : e ∈ s.tile i := by simp [tile,i]
    have hu := s.joined (hq i) hg hf hh ht hne
    refine (not_lt_of_ge (hmin _ hs)) (hf.decrease hh hall ?_ hne (hu _ ht))
    intro z hz
    by_cases hi : s.idx z = i
    · exact hu _ (by simp [tile,hi])
    exact hh.flat _ (.inl ((s.same B hi).mpr hz))
  have he (z) (hz : z ∈ s.row A ∪ F) : f (g z).1 = f (g z).2 := by
    rcases mem_union.mp hz with h|h
    · by_cases hy : z ∈ s.row B
      · exact hf.flat _ (.inl hy)
      apply sameF
      apply hb
      rw [symmDiff_comm]
      exact row_change h hy
    exact sameF _ (mem_image_of_mem _ h)
  have hr := connected_rank (S := s.row A ∪ F) (F := ∅)
    (show Connected g ((s.row A ∪ F) ∪ ∅) by simpa using hc) f he
  rw [hf.exact_rank,card_empty] at hr
  simpa using (repairRank_eq_zero_iff hall _ _).mp (Nat.eq_zero_of_le_zero hr)

end Switches

end
end RailBridge.SquareSwitch
