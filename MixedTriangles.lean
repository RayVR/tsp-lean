import MixedAxes
import SquareStates
import TourCertificate

/-!
# Walks on triangle blocks

The selected vertex of each triangle joins to the other two vertices.
This gives a path through all three vertices.
-/

namespace SquareAxes

open Finset FractionalCuts TourCertificate

noncomputable section

variable {T V : Type}

/-- Each triangle has one selected vertex. -/
def TriState [Fintype T] (t : T × Fin 3 → V) (D : V → Bool) : Prop :=
  ∀ i, (∑ p : Fin 3, bit (D (t (i,p)))) = 1

/-- The selected vertex joins to the other two vertices of its triangle. -/
def triWalk [Fintype T] [DecidableEq V]
    (t : T × Fin 3 → V) (D : V → Bool) (u w : V) : ℕ :=
  ∑ i, ∑ p : Fin 3, bit (D (t (i,p))) *
    ∑ q : Fin 3, if q = p then 0 else edgeUse (t (i,p)) (t (i,q)) u w

private theorem edgeUse_symm {W : Type} [DecidableEq W] (a b u w : W) :
    edgeUse a b u w = edgeUse a b w u := by
  simp [edgeUse, and_comm, add_comm]

private theorem sum_edgeUse {W : Type} [Fintype W] [DecidableEq W]
    (a b u : W) :
    (∑ w, edgeUse a b u w) =
      (if u = a then 1 else 0) + if u = b then 1 else 0 := by
  simp [edgeUse, ite_and, sum_add_distrib]

theorem triWalk_symm [Fintype T] [DecidableEq V]
    (t : T × Fin 3 → V) (D : V → Bool) (u w : V) :
    triWalk t D u w = triWalk t D w u := by
  simp only [triWalk, edgeUse_symm]

theorem triWalk_diag [Fintype T] [DecidableEq V]
    (t : T × Fin 3 → V) (D : V → Bool)
    (ht : Function.Injective t) (u : V) :
    triWalk t D u u = 0 := by
  simp only [triWalk]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro p _
  apply Nat.mul_eq_zero.mpr
  right
  apply sum_eq_zero
  intro q _
  split
  · rfl
  rename_i hpq
  have hpq' : p ≠ q := Ne.symm hpq
  have hne : t (i,p) ≠ t (i,q) := ht.ne (by simp [hpq'])
  have h1 : ¬(u = t (i,p) ∧ u = t (i,q)) := by
    rintro ⟨hup,huq⟩
    exact hne (hup.symm.trans huq)
  have h2 : ¬(u = t (i,q) ∧ u = t (i,p)) := by
    rintro ⟨huq,hup⟩
    exact hne (hup.symm.trans huq)
  simp [edgeUse,h1,h2]

private theorem triWalk_row_sum [Fintype T] [Fintype V] [DecidableEq V]
    (t : T × Fin 3 → V) (D : V → Bool) (u : V) :
    (∑ w, triWalk t D u w) =
      ∑ i, ∑ p : Fin 3, bit (D (t (i,p))) *
        ∑ q : Fin 3, if q = p then 0 else
          ((if u = t (i,p) then 1 else 0) +
            if u = t (i,q) then 1 else 0) := by
  unfold triWalk
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  split
  · simp
  rw [sum_edgeUse]

private theorem sum_selected_others [Fintype T] [DecidableEq V]
    {t : T × Fin 3 → V} (ht : Function.Injective t)
    {D : V → Bool} (hs : TriState t D) (i : T) (p : Fin 3) :
    (∑ j, ∑ r : Fin 3, bit (D (t (j,r))) *
      ∑ q : Fin 3, if q = r then 0 else
        ((if t (i,p) = t (j,r) then 1 else 0) +
          if t (i,p) = t (j,q) then 1 else 0)) =
      1 + bit (D (t (i,p))) := by
  rw [sum_eq_single i]
  · simp only [ht.eq_iff, Prod.mk.injEq]
    simp only [Fin.sum_univ_three]
    have hstate := hs i
    rw [Fin.sum_univ_three] at hstate
    fin_cases p <;>
      cases h0 : D (t (i,0)) <;>
      cases h1 : D (t (i,1)) <;>
      cases h2 : D (t (i,2)) <;>
      simp_all [bit]
  · intro j _ hji
    have hij : i ≠ j := Ne.symm hji
    apply sum_eq_zero
    intro r _
    apply Nat.mul_eq_zero.mpr
    right
    apply sum_eq_zero
    intro q _
    split
    · rfl
    simp [ht.eq_iff, hij]
  · simp

theorem Mixed.triWalk_row {I : Type} [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (h : Mixed v t x) {D : V → Bool} (hs : TriState t D)
    (i : T) (p : Fin 3) :
    (∑ w, triWalk t D (t (i,p)) w) = 1 + bit (D (t (i,p))) := by
  rw [triWalk_row_sum]
  exact sum_selected_others h.unique hs i p

theorem Mixed.triWalk_edge {I : Type} [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (h : Mixed v t x) (D : V → Bool) (i : T) {p q : Fin 3} (hpq : p ≠ q) :
    triWalk t D (t (i,p)) (t (i,q)) =
      bit (D (t (i,p))) + bit (D (t (i,q))) := by
  unfold triWalk
  rw [sum_eq_single i]
  · have heq (r s : Fin 3) : t (i,r) = t (i,s) ↔ r = s := by
      constructor
      · intro hrs
        exact congrArg Prod.snd (h.unique hrs)
      · intro hrs
        rw [hrs]
    fin_cases p <;> fin_cases q <;>
      simp_all [Fin.sum_univ_three, edgeUse, heq] <;> omega
  · intro j _ hji
    have hij : i ≠ j := Ne.symm hji
    apply sum_eq_zero
    intro r _
    apply Nat.mul_eq_zero.mpr
    right
    apply sum_eq_zero
    intro s _
    split
    · rfl
    rename_i hsr
    have hipr : t (i,p) ≠ t (j,r) := fun e => hij (congrArg Prod.fst (h.unique e))
    have hips : t (i,p) ≠ t (j,s) := fun e => hij (congrArg Prod.fst (h.unique e))
    have hiqr : t (i,q) ≠ t (j,r) := fun e => hij (congrArg Prod.fst (h.unique e))
    have hiqs : t (i,q) ≠ t (j,s) := fun e => hij (congrArg Prod.fst (h.unique e))
    simp [edgeUse, hipr, hips, hiqr, hiqs]
  · simp

theorem Mixed.triWalk_outside {I : Type} [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (_h : Mixed v t x) (D : V → Bool) {u : V} (hu : u ∉ Set.range t) :
    (∑ w, triWalk t D u w) = 0 := by
  rw [triWalk_row_sum]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro p _
  apply Nat.mul_eq_zero.mpr
  right
  apply sum_eq_zero
  intro q _
  split
  · rfl
  simp [show u ≠ t (i,p) from fun e => hu ⟨_,e.symm⟩,
    show u ≠ t (i,q) from fun e => hu ⟨_,e.symm⟩]

theorem Mixed.triWalk_zero_of_not_edge {I : Type}
    [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (_h : Mixed v t x) (D : V → Bool) {u w : V}
    (he : ∀ i p q, p ≠ q →
      ¬((u = t (i,p) ∧ w = t (i,q)) ∨ (u = t (i,q) ∧ w = t (i,p)))) :
    triWalk t D u w = 0 := by
  simp only [triWalk]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro p _
  apply Nat.mul_eq_zero.mpr
  right
  apply sum_eq_zero
  intro q _
  split
  · rfl
  rename_i hpq
  have hpq' : p ≠ q := Ne.symm hpq
  simp only [edgeUse]
  split
  · rename_i huv
    exact (he i p q hpq' (Or.inl huv)).elim
  split
  · rename_i huv
    exact (he i p q hpq' (Or.inr huv)).elim
  rfl

theorem Mixed.triWalk_constant {I : Type}
    [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (h : Mixed v t x) {D : V → Bool} (hs : TriState t D)
    (f : V → Bool)
    (hf : ∀ u w, 0 < triWalk t D u w → f u = f w) :
    ∀ i p q, f (t (i,p)) = f (t (i,q)) := by
  intro i p q
  have hstate := hs i
  rw [Fin.sum_univ_three] at hstate
  have hjoin {r s : Fin 3} (hr : D (t (i,r)) = true) (hrs : r ≠ s) :
      f (t (i,r)) = f (t (i,s)) := by
    apply hf
    have hq : 1 ≤ ∑ q : Fin 3,
        if q = r then 0 else edgeUse (t (i,r)) (t (i,q)) (t (i,r)) (t (i,s)) := by
      have hsone : (if s = r then 0 else
          edgeUse (t (i,r)) (t (i,s)) (t (i,r)) (t (i,s))) = 1 := by
        have hsr : s ≠ r := Ne.symm hrs
        simp [hrs, hsr, edgeUse, h.unique.eq_iff]
      rw [← hsone]
      exact single_le_sum
        (s := univ)
        (f := fun q : Fin 3 => if q = r then 0 else
          edgeUse (t (i,r)) (t (i,q)) (t (i,r)) (t (i,s)))
        (fun _ _ => Nat.zero_le _) (mem_univ s)
    have hp : bit (D (t (i,r))) *
        (∑ q : Fin 3, if q = r then 0 else
          edgeUse (t (i,r)) (t (i,q)) (t (i,r)) (t (i,s))) ≤
        ∑ p : Fin 3, bit (D (t (i,p))) *
          ∑ q : Fin 3, if q = p then 0 else
            edgeUse (t (i,p)) (t (i,q)) (t (i,r)) (t (i,s)) :=
      single_le_sum
        (s := univ)
        (f := fun p : Fin 3 => bit (D (t (i,p))) *
          ∑ q : Fin 3, if q = p then 0 else
            edgeUse (t (i,p)) (t (i,q)) (t (i,r)) (t (i,s)))
        (fun _ _ => Nat.zero_le _) (mem_univ r)
    have hi : (∑ p : Fin 3, bit (D (t (i,p))) *
          ∑ q : Fin 3, if q = p then 0 else
            edgeUse (t (i,p)) (t (i,q)) (t (i,r)) (t (i,s))) ≤
        triWalk t D (t (i,r)) (t (i,s)) := by
      unfold triWalk
      exact single_le_sum
        (s := univ)
        (f := fun j : T => ∑ p : Fin 3, bit (D (t (j,p))) *
          ∑ q : Fin 3, if q = p then 0 else
            edgeUse (t (j,p)) (t (j,q)) (t (i,r)) (t (i,s)))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hone : bit (D (t (i,r))) = 1 := by simp [bit,hr]
    have hterm : 1 ≤ bit (D (t (i,r))) *
        (∑ q : Fin 3, if q = r then 0 else
          edgeUse (t (i,r)) (t (i,q)) (t (i,r)) (t (i,s))) := by
      simpa [hone] using hq
    exact Nat.zero_lt_of_lt (hterm.trans (hp.trans hi))
  cases h0 : D (t (i,0)) <;>
    cases h1 : D (t (i,1)) <;>
    cases h2 : D (t (i,2)) <;>
    simp_all [bit]
  all_goals first
    | have h20 := hjoin h2 (show (2 : Fin 3) ≠ 0 by decide)
      have h21 := hjoin h2 (show (2 : Fin 3) ≠ 1 by decide)
      fin_cases p <;> fin_cases q <;> simp_all
    | have h10 := hjoin h1 (show (1 : Fin 3) ≠ 0 by decide)
      have h12 := hjoin h1 (show (1 : Fin 3) ≠ 2 by decide)
      fin_cases p <;> fin_cases q <;> simp_all
    | have h01 := hjoin h0 (show (0 : Fin 3) ≠ 1 by decide)
      have h02 := hjoin h0 (show (0 : Fin 3) ≠ 2 by decide)
      fin_cases p <;> fin_cases q <;> simp_all

#print axioms Mixed.triWalk_row
#print axioms Mixed.triWalk_outside
#print axioms Mixed.triWalk_constant

end
end SquareAxes
