import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Sym2

/-!
# A cyclic orientation of degree-two port incidences

A loopless degree-two multigraph has a balanced orientation. Its edges and
ports are in bijection, and the oriented heads define a port permutation.
-/

namespace RailBridge

open Finset

noncomputable section

/-- Every loopless multigraph with degree two at each port is the unordered
arc multiset of a permutation of the ports. -/
theorem port_orientation {I E : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E]
    (g : E → (I × Bool) × (I × Bool))
    (hloop : ∀ e, (g e).1.1 ≠ (g e).2.1)
    (hdegree : ∀ p : I × Bool,
      (univ.filter fun e => (g e).1 = p ∨ (g e).2 = p).card = 2) :
    ∃ (R : Equiv.Perm (I × Bool)) (φ : E ≃ I × Bool),
      ∀ e, s(φ e, R (φ e)) = s((g e).1, (g e).2) := by
  classical
  let incident (e : E) (p : I × Bool) : Prop := (g e).1 = p ∨ (g e).2 = p
  have hends (e : E) : (univ.filter fun p => incident e p).card = 2 := by
    have heq : univ.filter (incident e) = {(g e).1, (g e).2} := by
      ext p
      simp [incident, eq_comm]
    rw [heq]
    simp [Prod.ext_iff, hloop e]
  have hcount (A : Finset E) :
      (∑ p : I × Bool, (A.filter (fun e => incident e p)).card) = 2 * A.card := by
    calc
      (∑ p : I × Bool, (A.filter (fun e => incident e p)).card) =
          ∑ p : I × Bool, ∑ e ∈ A, if incident e p then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro p _
        rw [card_filter]
      _ = ∑ e ∈ A, ∑ p, if incident e p then (1 : ℕ) else 0 := by
        rw [sum_comm]
      _ = ∑ e ∈ A, 2 := by
        apply sum_congr rfl
        intro e _
        rw [← card_filter, hends]
      _ = 2 * A.card := by simp [mul_comm]
  have hcard : Fintype.card E = Fintype.card (I × Bool) := by
    have hc := hcount univ
    have hd : (∑ p : I × Bool, (univ.filter (fun e => incident e p)).card) =
        2 * Fintype.card (I × Bool) := by
      calc
        _ = ∑ _p : I × Bool, 2 := by
          apply sum_congr rfl
          intro p _
          simpa [incident, eq_comm] using hdegree p
        _ = _ := by simp [mul_comm]
    simpa using (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (hc.symm.trans hd))
  have hhall (A : Finset E) :
      A.card ≤ (univ.filter fun p : I × Bool => ∃ e ∈ A, incident e p).card := by
    let N := univ.filter fun p : I × Bool => ∃ e ∈ A, incident e p
    have hzero (p : I × Bool) (hp : p ∉ N) :
        (A.filter (fun e => incident e p)).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨heA, hei⟩ := mem_filter.mp he
      exact hp (mem_filter.mpr ⟨mem_univ _, e, heA, hei⟩)
    have hc : 2 * A.card = ∑ p ∈ N, (A.filter (fun e => incident e p)).card := by
      rw [← hcount A]
      symm
      rw [sum_subset (subset_univ N)]
      intro p _ hp
      exact hzero p hp
    have hlocal (p : I × Bool) :
        (A.filter (fun e => incident e p)).card ≤ 2 := by
      rw [← hdegree p]
      apply card_le_card
      intro e he
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
    have : 2 * A.card ≤ 2 * N.card := by
      rw [hc]
      calc
        (∑ p ∈ N, (A.filter (fun e => incident e p)).card) ≤ ∑ _p ∈ N, 2 :=
          sum_le_sum fun p _ => hlocal p
        _ = 2 * N.card := by simp [mul_comm]
    simpa [N] using (show A.card ≤ N.card by omega)
  obtain ⟨tail, htailInj, htail⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective incident).mp hhall
  have htailBij : Function.Bijective tail :=
    (Fintype.bijective_iff_injective_and_card tail).2 ⟨htailInj, hcard⟩
  let φ : E ≃ I × Bool := Equiv.ofBijective tail htailBij
  let head (e : E) : I × Bool :=
    if φ e = (g e).1 then (g e).2 else (g e).1
  have htailIncident (e : E) : incident e (φ e) := by
    simpa only [φ, Equiv.ofBijective_apply] using htail e
  have horient (e : E) :
      (φ e = (g e).1 ∧ head e = (g e).2) ∨
        (φ e = (g e).2 ∧ head e = (g e).1) := by
    rcases htailIncident e with h | h
    · exact Or.inl ⟨h.symm, by simp [head, h.symm]⟩
    · right
      refine ⟨h.symm, ?_⟩
      have hne : φ e ≠ (g e).1 := by
        intro he
        have : (g e).2 = (g e).1 := h.trans he
        exact hloop e (congrArg (fun p : I × Bool => p.1) this).symm
      simp [head, hne]
  have hheadSurj : Function.Surjective head := by
    intro p
    let e₀ := φ.symm p
    let S := univ.filter fun e => incident e p
    have he₀S : e₀ ∈ S := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have ht : φ e₀ = p := φ.apply_symm_apply p
      simpa [ht] using htailIncident e₀
    have hScard : S.card = 2 := by
      simpa [S, incident, eq_comm] using hdegree p
    have hpos : 0 < (S.erase e₀).card := by
      rw [card_erase_of_mem he₀S, hScard]
      omega
    obtain ⟨e, he⟩ := card_pos.mp hpos
    have heS : e ∈ S := (mem_erase.mp he).2
    have hene : e ≠ e₀ := (mem_erase.mp he).1
    have htne : φ e ≠ p := by
      intro ht
      have : e = e₀ := φ.injective (ht.trans (φ.apply_symm_apply p).symm)
      exact hene this
    refine ⟨e, ?_⟩
    rcases horient e with h | h <;> rcases h with ⟨ht, hh⟩
    · have hp : p = (g e).2 := by
        rcases (mem_filter.mp heS).2 with hp | hp
        · exact (htne (ht.trans hp)).elim
        · exact hp.symm
      exact hh.trans hp.symm
    · have hp : p = (g e).1 := by
        rcases (mem_filter.mp heS).2 with hp | hp
        · exact hp.symm
        · exact (htne (ht.trans hp)).elim
      exact hh.trans hp.symm
  have hheadBij : Function.Bijective head :=
    (Fintype.bijective_iff_surjective_and_card head).2 ⟨hheadSurj, hcard⟩
  let ψ : E ≃ I × Bool := Equiv.ofBijective head hheadBij
  let R : Equiv.Perm (I × Bool) := φ.symm.trans ψ
  refine ⟨R, φ, fun e => ?_⟩
  have hR : R (φ e) = head e := by simp [R, ψ]
  rw [hR]
  rcases horient e with h | h
  · exact Sym2.eq_iff.mpr (Or.inl h)
  · exact Sym2.eq_iff.mpr (Or.inr h)

#print axioms port_orientation

end
end RailBridge
