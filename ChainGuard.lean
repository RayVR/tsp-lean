import ChainMarks

/-!
# Terminal chains with guards

A rooted selected edge must occur in the set of guard edges.
-/

namespace TerminalChains

open Finset OddConditioning

variable {V : Type} [Fintype V] [DecidableEq V]
variable {τ : V → V} {A : Finset V} {S P : Finset (V × V)}

omit [Fintype V] [DecidableEq V] in
theorem Guard.mono {x : V} {m n : ℕ} (h : Guard τ P x n) (hmn : m ≤ n) :
    Guard τ P x m := by
  induction m generalizing x n with
  | zero => trivial
  | succ m ih =>
      cases n with
      | zero => omega
      | succ n =>
          obtain ⟨y, hy, hnext⟩ := h
          exact ⟨y, hy, ih hnext (by omega)⟩

omit [Fintype V] in
private theorem matching_forces_mate {x y z : V}
    (hM : IsMatching (P ∪ S))
    (hS : (x, y) ∈ S ∨ (y, x) ∈ S)
    (hP : (x, z) ∈ P ∨ (z, x) ∈ P) : z = y := by
  have hxy : x ≠ y := by
    rcases hS with hS | hS
    · exact hM.1 (x, y) (mem_union_right _ hS)
    · exact Ne.symm (hM.1 (y, x) (mem_union_right _ hS))
  rcases hS with hS | hS <;> rcases hP with hP | hP
  · have hs := hM.2 (x, z) (mem_union_left _ hP) (x, y) (mem_union_right _ hS)
      (Or.inl rfl)
    rcases hs with hs | hs <;> simp only [Prod.mk.injEq] at hs
    · exact hs.2
    · exact False.elim (hxy hs.1)
  · have hs := hM.2 (z, x) (mem_union_left _ hP) (x, y) (mem_union_right _ hS)
      (Or.inr (Or.inr (Or.inl rfl)))
    rcases hs with hs | hs <;> simp only [Prod.mk.injEq] at hs
    · exact False.elim (hxy hs.2)
    · exact hs.1
  · have hs := hM.2 (x, z) (mem_union_left _ hP) (y, x) (mem_union_right _ hS)
      (Or.inr (Or.inl rfl))
    rcases hs with hs | hs <;> simp only [Prod.mk.injEq] at hs
    · exact False.elim (hxy hs.1)
    · exact hs.2
  · have hs := hM.2 (z, x) (mem_union_left _ hP) (y, x) (mem_union_right _ hS)
      (Or.inr (Or.inr (Or.inr rfl)))
    rcases hs with hs | hs <;> simp only [Prod.mk.injEq] at hs
    · exact hs.1
    · exact False.elim (hxy hs.2)

omit [Fintype V] in
private theorem exists_incident (hτ : Function.Involutive τ)
    (hA : ∀ x ∈ A, τ x ∈ A) (hroot : Rooted τ A S) (hne : S.Nonempty) :
    ∃ e ∈ S, e.1 ∈ A ∨ e.2 ∈ A := by
  by_contra hall
  push_neg at hall
  obtain ⟨e, he⟩ := hne
  obtain ⟨a, ha, hlink⟩ := hroot e he
  let f : V → Bool := fun x => decide (x ∈ A)
  have hf : Respects τ S f := by
    constructor
    · intro x
      simp only [f, decide_eq_decide]
      constructor
      · exact hA x
      · intro hx
        have := hA (τ x) hx
        simpa [hτ x] using this
    · intro q hq
      have hq' := hall q hq
      simp [f, hq'.1, hq'.2]
  have haf : f a = true := by simp [f, ha]
  have hef : f e.1 = false := by simp [f, (hall e he).1]
  exact Bool.noConfusion (haf.symm.trans (hlink f hf) |>.trans hef)

/-- Each rooted selected edge occurs in the set of guard edges. -/
theorem rooted_edges_guarded (hτ : Function.Involutive τ)
    (hA : ∀ x ∈ A, τ x ∈ A) (hroot : Rooted τ A S)
    {d : ℕ} (hcard : S.card ≤ d) (hguard : ∀ x ∈ A, Guard τ P x d)
    (hmatch : IsMatching (P ∪ S)) :
    ∀ e ∈ S, e ∈ P ∨ (e.2, e.1) ∈ P := by
  induction d generalizing A S with
  | zero =>
      have hSempt : S = ∅ := card_eq_zero.mp (by omega)
      simp [hSempt]
  | succ d ih =>
      by_cases hSempt : S = ∅
      · simp [hSempt]
      · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hSempt
        obtain ⟨e, heS, heA⟩ := exists_incident hτ hA hroot hne
        rcases e with ⟨a, b⟩
        let x := if a ∈ A then a else b
        let y := if a ∈ A then b else a
        have hxA : x ∈ A := by
          dsimp [x]
          split_ifs with ha
          · exact ha
          · exact heA.resolve_left ha
        have horient : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
          dsimp [x, y]
          split_ifs <;> simp_all
        have hsel : (x, y) ∈ S ∨ (y, x) ∈ S := by
          rcases horient with h | h
          · exact .inl (by simpa [h.1, h.2] using heS)
          · exact .inr (by simpa [h.1, h.2] using heS)
        obtain ⟨z, hzP, hzGuard⟩ := hguard x hxA
        have hzy : z = y := matching_forces_mate hmatch hsel hzP
        subst z
        have heP : (a, b) ∈ P ∨ (b, a) ∈ P := by
          rcases horient with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
          · simpa [hxa, hyb] using hzP
          · simpa [hxb, hya, or_comm] using hzP
        let R := S.erase (a, b)
        let A' := insert y (insert (τ y) A)
        have hSR : insert (a, b) R = S := insert_erase heS
        have hRcard : R.card ≤ d := by
          dsimp [R]
          rw [card_erase_of_mem heS]
          omega
        have hAclosed : ∀ q ∈ A', τ q ∈ A' := by
          intro q hq
          simp only [A', mem_insert] at hq ⊢
          rcases hq with rfl | rfl | hq
          · exact .inr (.inl rfl)
          · exact .inl (hτ y)
          · exact .inr (.inr (hA q hq))
        have hxA' : x ∈ A' := by simp [A', hxA]
        have hyA' : y ∈ A' := by simp [A']
        have haA' : a ∈ A' := by
          rcases horient with h | h
          · exact h.1 ▸ hxA'
          · exact h.2 ▸ hyA'
        have hbA' : b ∈ A' := by
          rcases horient with h | h
          · exact h.2 ▸ hyA'
          · exact h.1 ▸ hxA'
        have hguard' : ∀ q ∈ A', Guard τ P q d := by
          intro q hq
          simp only [A', mem_insert] at hq
          rcases hq with rfl | rfl | hq
          · cases d with
            | zero => trivial
            | succ k =>
                refine ⟨x, ?_, ?_⟩
                · exact hzP.elim (fun h => .inr h) (fun h => .inl h)
                · exact Guard.mono (hguard (τ x) (hA x hxA)) (by omega)
          · exact hzGuard
          · exact Guard.mono (hguard q hq) (by omega)
        have hroot' : Rooted τ A' R := by
          intro q hq
          obtain ⟨c, hcA, hcLink⟩ := hroot q (hSR ▸ mem_insert_of_mem hq)
          by_cases hqU : q.1 ∈ part τ R a ∪ part τ R b
          · rcases mem_union.mp hqU with hqa | hqb
            · exact ⟨a, haA', mem_part.mp hqa⟩
            · exact ⟨b, hbA', mem_part.mp hqb⟩
          · have hcPart : c ∈ part τ (insert (a, b) R) q.1 :=
              mem_part.mpr ((linked_equiv τ _).symm (hSR ▸ hcLink))
            rw [part_insert_of_not_mem hqU] at hcPart
            exact ⟨c, by simp [A', hcA],
              (linked_equiv τ R).symm (mem_part.mp hcPart)⟩
        have hmatch' : IsMatching (P ∪ R) := by
          apply isMatching_subset _ hmatch
          intro q hq
          simp only [mem_union] at hq ⊢
          exact hq.elim .inl (fun h => .inr (hSR ▸ mem_insert_of_mem h))
        have hrec := ih hAclosed hroot' hRcard hguard' hmatch'
        intro q hq
        by_cases hqe : q = (a, b)
        · subst q
          exact heP
        · exact hrec q (mem_erase.mpr ⟨hqe, hq⟩)

#print axioms rooted_edges_guarded

end TerminalChains
