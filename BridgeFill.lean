import BridgeMixture

/-!
# Fill unused cap capacity away from bridges

A dummy pair uses a direct edge and a shortcut into the same tip. The tip
must be unmarked. The tail must have no bridge at that port. Count the
eligible rows separately for each edge and direction.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset

variable {I J : Type} [DecidableEq I] [Fintype J] {k : ℕ} {R : Equiv.Perm (I × Bool)}

/-- Use the edge at p into an unmarked head. Edge e shares its tail port. -/
def spaces (S T : J → Finset (I × Bool)) (u : J → ℕ) (p e : I × Bool) : ℕ :=
  ∑ j, if p ∉ S j ∧ p ∉ T j ∧ e ∉ T j ∧ u j = 1 then 1 else 0

private theorem fill (S T : J → Finset (I × Bool)) (u : J → ℕ) (p : I × Bool)
    (he : Even (copies S p))
    (hb : copies S p + 2 * copies T p ≤ 6*k)
    (ha : 6*k ≤ copies S p + 2 * copies T p + 2 * spaces S T u p (R.symm p)) :
    ∃ b : J → ℕ, (∑ j, b j) + 2 * copies T p = 6*k ∧
      ∀ j, b j = (if p ∈ S j then 1 else 0) ∨
        p ∉ S j ∧ p ∉ T j ∧ R.symm p ∉ T j ∧ u j = 1 ∧ b j = 2 := by
  classical
  let A := univ.filter fun j => p ∉ S j ∧ p ∉ T j ∧ R.symm p ∉ T j ∧ u j = 1
  have hle : A.card = spaces S T u p (R.symm p) := by unfold A; rw [card_filter]; rfl
  obtain ⟨m,hm⟩ := he
  obtain ⟨D,hd,hD⟩ := exists_subset_card_eq
    (show 3*k - m - copies T p ≤ A.card by omega)
  refine ⟨fun j => (if p ∈ S j then 1 else 0) + if j ∈ D then 2 else 0,?_,?_⟩
  · rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,hD,smul_eq_mul]
    unfold copies at hm hb ⊢
    omega
  intro j
  by_cases hj : j ∈ D
  · obtain ⟨hs,ht,hprev,hu⟩ := (mem_filter.mp (hd hj)).2
    exact .inr ⟨hs,ht,hprev,hu,by simp [hj,hs]⟩
  exact .inl (by simp [hj])

omit [Fintype J] in
theorem bridge_outside {A B : Finset (I × Bool)} {p}
    (h : Minimal (fun U => Connected (fun p => (p.1,(R p).1)) (A ∪ U)) B)
    (hp : p ∈ B) : p ∉ A := by
  intro ha
  have heq : A ∪ B.erase p = A ∪ B := by
    ext e
    by_cases h' : e = p
    · simp [h',ha]
    simp [h']
  have hle := h.2 (show Connected (fun p => (p.1,(R p).1))
    (A ∪ B.erase p) from heq.symm ▸ h.1) (erase_subset _ _)
  exact (mem_erase.mp (hle hp)).1 rfl

variable [Fintype I]

theorem bridge_rows (S T : J → Finset (I × Bool)) (u : J → I → ℕ)
    (hjoin : ∀ j, Minimal (fun U => Connected (fun p => (p.1,(R p).1)) (S j ∪ U)) (T j))
    (hu : ∀ j i, u j i ≤ 1)
    (hs : ∀ j p, u j p.1 =
      ((if p ∈ S j then 1 else 0) + if R.symm p ∈ S j then 1 else 0) % 2)
    (he : ∀ p, Even (copies S p))
    (hb : ∀ p, copies S p + 2 * copies T p ≤ 6*k)
    (ha : ∀ p, 6*k ≤ copies S p + 2 * copies T p +
      2 * spaces S T (fun j => u j (R p).1) p (R.symm p)) :
    ∃ d : J → CapRow R, (∀ j, (d j).u = u j) ∧
      (∀ j, (univ.filter fun p => (d j).x p + (d j).y p = 1) = S j) ∧
      (∀ j, ∀ p ∈ ends R (T j), (d j).y p = 0) ∧
      ∀ p, (∑ j, ((d j).x p + (d j).y p)) + 2 * copies T p = 6*k := by
  classical
  choose b hsum hfill using fun p => fill (R := R) S T (fun j => u j (R p).1) p
    (he p) (hb p) (ha p)
  let s (j) (p : I × Bool) : ℕ := if p ∈ S j then 1 else 0
  have hs' (j p) : s j p ≤ 1 := by unfold s; split <;> omega
  have hd (j p) : b p j = s j p ∨ s j p = 0 ∧ u j (R p).1 = 1 ∧ b p j = 2 := by
    rcases hfill p j with h | ⟨h,_,_,h₁,h₂⟩
    · exact .inl h
    exact .inr ⟨by simp [s,h],h₁,h₂⟩
  have hloc (j p) := put_edges (b := b p j) (d := b (R.symm p) j) (hs' j p)
    (hs' j (R.symm p)) (hs j p) ((hd j p).imp_right fun h => ⟨h.1,h.2.2⟩)
    (by simpa using hd j (R.symm p))
  choose x y hx hy hxy hbal hone using hloc
  have hzero (j p) (hp : p ∈ T j) : b p j = 0 := by
    have hnot := bridge_outside (hjoin j) hp
    rcases hfill p j with h | h
    · simpa [hnot] using h
    exact (h.2.1 hp).elim
  refine ⟨fun j => ⟨u j,x j,y j,hu j,hx j,hy j,fun p => by
    rw [hxy]; exact hbal j p⟩,fun _ => rfl,?_,?_,?_⟩
  · intro j
    ext p
    simp [hone,s]
  · intro j p hp
    change y j p = 0
    have := hxy j p
    rcases mem_ends.mp hp with h | h
    · have := hzero j p h
      omega
    have := hzero j _ h
    have := hbal j p
    have := hs' j p
    have : b p j = s j p := (hfill p j).resolve_right fun hh => hh.2.2.1 h
    omega
  intro p
  simpa only [hxy] using hsum p

#print axioms bridge_rows

end RailBridge.Subdivision.Triangles.CapRow
