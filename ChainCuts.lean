import CliqueDegree
import ChainIdentity
import ChainOutside
import ChainPiece

/-!
The local chain costs give each nonconstant cut a minimum weight of two.
-/

namespace CliqueChain

open Finset FractionalCuts CutObjectives

noncomputable section

variable {h : ℕ}

private theorem leaves_same_of_all_small (hh : 1 ≤ h) (S : Finset (City h))
    (hall : ∀ i : Fin h, piece S i < 1)
    (hsmall : ∀ i : Fin h, piece S i < 1 → ∀ a : Fin 3,
      (Sum.inl (i, a) ∈ S ↔ Sum.inr (port i 1) ∈ S) ∧
        (Sum.inr (port i a) ∈ S ↔ Sum.inr (port i 1) ∈ S)) :
    ∀ j ∈ leaves h, ∀ k ∈ leaves h, (Sum.inr j ∈ S ↔ Sum.inr k ∈ S) := by
  cases h with
  | zero => omega
  | succ h =>
      let root : City (h + 1) := .inr (.inr 0)
      have hmiddle : ∀ i : Fin (h + 1),
          Sum.inr (port i 1) ∈ S ↔ root ∈ S := by
        intro i
        induction i using Fin.induction with
        | zero =>
            have hleft := (hsmall 0 (hall 0) 0).2
            simpa [root, port] using hleft.symm
        | succ i ih =>
            have hright := (hsmall i.castSucc (hall i.castSucc) 2).2
            have hleft := (hsmall i.succ (hall i.succ) 0).2
            have hstep : Sum.inr (port i.succ 1) ∈ S ↔
                Sum.inr (port i.castSucc 1) ∈ S := by
              simpa [port] using hleft.symm.trans hright
            exact hstep.trans ih
      have hleaf (j : Tooth (h + 1)) (hj : j ∈ leaves (h + 1)) :
          Sum.inr j ∈ S ↔ root ∈ S := by
        rcases j with j | j
        · exact hmiddle j
        · simp [leaves] at hj
          rcases hj with rfl | rfl
          · rfl
          · have hright := (hsmall (Fin.last h) (hall (Fin.last h)) 2).2
            have hlast := hmiddle (Fin.last h)
            simpa [root, port] using hright.trans hlast
      intro j hj k hk
      exact (hleaf j hj).trans (hleaf k hk).symm

private theorem all_same_of_bounds (hh : 1 ≤ h) (S : Finset (City h))
    (hleaf : ∀ j ∈ leaves h, ∀ k ∈ leaves h,
      (Sum.inr j ∈ S ↔ Sum.inr k ∈ S))
    (hpair : ∀ i j : Fin h, i ≠ j → piece S i < 1 ∨ piece S j < 1)
    (hlt2 : ∀ i : Fin h, piece S i < 2)
    (hsmall : ∀ i : Fin h, piece S i < 1 → ∀ a : Fin 3,
      (Sum.inl (i, a) ∈ S ↔ Sum.inr (port i 1) ∈ S) ∧
        (Sum.inr (port i a) ∈ S ↔ Sum.inr (port i 1) ∈ S))
    (hmiddle : ∀ i : Fin h, piece S i < 2 →
      (∀ a : Fin 3, Sum.inr (port i a) ∈ S ↔ Sum.inr (port i 1) ∈ S) →
      ∀ a : Fin 3, Sum.inl (i, a) ∈ S ↔ Sum.inr (port i 1) ∈ S) :
    ∀ u : City h, u ∈ S ↔ Sum.inr (Sum.inr 0) ∈ S := by
  cases h with
  | zero => omega
  | succ h =>
      let root : City (h + 1) := .inr (.inr 0)
      have hroot : (.inr 0 : Tooth (h + 1)) ∈ leaves (h + 1) := by simp [leaves]
      have hmiddleLeaf (i : Fin (h + 1)) : port i 1 ∈ leaves (h + 1) := by
        simp [port, leaves]
      have hother (i j : Fin (h + 1)) (hij : i ≠ j) (hi : ¬piece S i < 1) :
          piece S j < 1 := by
        rcases hpair i j hij with hi' | hj
        · exact (hi hi').elim
        · exact hj
      have hports (i : Fin (h + 1)) : ∀ a : Fin 3,
          Sum.inr (port i a) ∈ S ↔ Sum.inr (port i 1) ∈ S := by
        by_cases hi : piece S i < 1
        · exact fun a => (hsmall i hi a).2
        · have hleft : Sum.inr (port i 0) ∈ S ↔ Sum.inr (port i 1) ∈ S := by
            by_cases hi0 : i.val = 0
            · have hieq : i = 0 := Fin.ext hi0
              subst i
              exact hleaf (.inr 0) hroot (port 0 1) (hmiddleLeaf 0)
            · let j : Fin (h + 1) := ⟨i.val - 1, by omega⟩
              have hji : j ≠ i := by
                intro heq
                have hval := congrArg Fin.val heq
                change i.val - 1 = i.val at hval
                omega
              have hj := hother i j (Ne.symm hji) hi
              have hjright := (hsmall j hj 2).2
              have hjleaf := hleaf (port j 1) (hmiddleLeaf j)
                (port i 1) (hmiddleLeaf i)
              have hjport : port j 2 = port i 0 := by
                change Sum.inr j.succ = Sum.inr i.castSucc
                congr 1
                apply Fin.ext
                simp [j]
                omega
              rw [hjport] at hjright
              exact hjright.trans hjleaf
          have hright : Sum.inr (port i 2) ∈ S ↔ Sum.inr (port i 1) ∈ S := by
            by_cases hilast : i.val = h
            · have hieq : i = Fin.last h := Fin.ext hilast
              subst i
              exact hleaf (port (Fin.last h) 2) (by simp [port, leaves])
                (port (Fin.last h) 1) (hmiddleLeaf (Fin.last h))
            · let j : Fin (h + 1) := ⟨i.val + 1, by omega⟩
              have hji : j ≠ i := by
                intro heq
                have hval := congrArg Fin.val heq
                change i.val + 1 = i.val at hval
                omega
              have hj := hother i j (Ne.symm hji) hi
              have hjleft := (hsmall j hj 0).2
              have hjleaf := hleaf (port j 1) (hmiddleLeaf j)
                (port i 1) (hmiddleLeaf i)
              have hjport : port j 0 = port i 2 := by
                change Sum.inr j.castSucc = Sum.inr i.succ
                congr 1
              rw [hjport] at hjleft
              exact hjleft.trans hjleaf
          intro a
          fin_cases a
          · exact hleft
          · rfl
          · exact hright
      have hhandle (i : Fin (h + 1)) (a : Fin 3) :
          Sum.inl (i, a) ∈ S ↔ Sum.inr (port i 1) ∈ S :=
        hmiddle i (hlt2 i) (hports i) a
      intro u
      rcases u with ⟨i, a⟩ | t
      · exact (hhandle i a).trans
          (hleaf (port i 1) (hmiddleLeaf i) (.inr 0) hroot)
      · rcases t with i | j
        · exact hleaf (.inl i) (by simp [leaves]) (.inr 0) hroot
        · by_cases hjlast : j.val = h + 1
          · have hjeq : j = Fin.last (h + 1) := Fin.ext hjlast
            subst j
            exact hleaf (.inr (Fin.last (h + 1))) (by simp [leaves]) (.inr 0) hroot
          · let i : Fin (h + 1) := ⟨j.val, by omega⟩
            have hi := hports i 0
            have hileaf := hleaf (port i 1) (hmiddleLeaf i) (.inr 0) hroot
            simpa [port, i] using hi.trans hileaf

/-- Each nonconstant cut of the clique chain has weight two or more. -/
theorem chain_cuts (hh : 1 ≤ h) (S : Finset (City h))
    (hSne : S.Nonempty) (hSuniv : S ≠ univ) :
    2 ≤ cutWeight point S := by
  by_contra hnot
  have hlt : cutWeight point S < 2 := lt_of_not_ge hnot
  have hid := chain_identity S
  have hsum_nonneg : 0 ≤ ∑ i : Fin h, piece S i :=
    sum_nonneg fun i _ => piece_nonneg S i
  have hout_nonneg := outside_nonneg S
  have hlt2 (i : Fin h) : piece S i < 2 := by
    have hle : piece S i ≤ ∑ j : Fin h, piece S j :=
      single_le_sum (fun j _ => piece_nonneg S j) (mem_univ i)
    linarith
  have hpair (i j : Fin h) (hij : i ≠ j) : piece S i < 1 ∨ piece S j < 1 := by
    by_contra hp
    push_neg at hp
    have hpairle : piece S i + piece S j ≤ ∑ k : Fin h, piece S k := by
      have hle : (∑ k ∈ ({i, j} : Finset (Fin h)), piece S k) ≤
          ∑ k : Fin h, piece S k :=
        sum_le_sum_of_subset_of_nonneg (by simp)
          (fun k _ _ => piece_nonneg S k)
      simpa [hij] using hle
    linarith
  have hleaf : ∀ j ∈ leaves h, ∀ k ∈ leaves h,
      (Sum.inr j ∈ S ↔ Sum.inr k ∈ S) := by
    by_cases hout : outside S < 1
    · exact outside_small (leaves_card hh) S hout
    · have hall (i : Fin h) : piece S i < 1 := by
        by_contra hi
        have hi' : 1 ≤ piece S i := le_of_not_gt hi
        have hle : piece S i ≤ ∑ j : Fin h, piece S j :=
          single_le_sum (fun j _ => piece_nonneg S j) (mem_univ i)
        linarith
      exact leaves_same_of_all_small hh S hall (fun i hi => piece_small S i hi)
  have hall := all_same_of_bounds hh S hleaf hpair hlt2
    (fun i hi => piece_small S i hi) (fun i hi => piece_middle S i hi)
  obtain ⟨u, hu⟩ := hSne
  have hroot := (hall u).mp hu
  apply hSuniv
  apply eq_univ_of_forall
  intro z
  exact (hall z).mpr hroot

#print axioms chain_cuts

end

end CliqueChain
