import SearchLaw.Deletion
import CapAlternation

/-!
# A fixed edge and free counts on the other edges

Prescribe parity at the two ends of a deleted edge. Insert the edge in each row.
The extra copies of the two connectors have no effect on the other pairs.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E} {t : E}

private def restore (g : E → V × V) (t : E) (Y : Finset ((E ⊕ V) ⊕ Unit)) :
    Finset (E ⊕ V) :=
  let X := (univ.erase (Sum.inl t)).filter fun e => Sum.inl e ∈ Y
  let A := if Sum.inl (.inl t) ∈ Y then {Sum.inr (g t).1} else ∅
  let B := if Sum.inr () ∈ Y then {Sum.inr (g t).2} else ∅
  symmDiff (symmDiff (symmDiff X A) B) {Sum.inl t}

private theorem restore_sum (g : E → V × V) (t : E) (Y : Finset ((E ⊕ V) ⊕ Unit))
    (p : E ⊕ V → ZMod 2) :
    (∑ e ∈ restore g t Y, p e) =
      (∑ e ∈ Y, p (Sum.elim
        (fun i => if i = .inl t then .inr (g t).1 else i) (fun _ => .inr (g t).2) e)) +
        p (.inl t) := by
  simp only [restore,sum_symmDiff,sum_singleton]
  conv => rhs; lhs; arg 1; rw [show Y = univ.filter (fun i => i ∈ Y) by simp]
  rw [sum_filter,sum_filter,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr]
  rw [← sum_erase_add univ (fun i : E ⊕ V =>
      if Sum.inl i ∈ Y then p (if i = .inl t then .inr (g t).1 else i) else 0)
      (mem_univ (.inl t))]
  have hh (i : E ⊕ V) (hi : i ∈ univ.erase (.inl t)) :
      (if Sum.inl i ∈ Y then p (if i = .inl t then .inr (g t).1 else i) else 0) =
        if Sum.inl i ∈ Y then p i else 0 := by rw [if_neg (mem_erase.mp hi).1]
  rw [sum_congr rfl hh]
  by_cases ha : Sum.inl (.inl t) ∈ Y <;> by_cases hb : Sum.inr () ∈ Y <;> simp [ha,hb]

private theorem restored_edge (g : E → V × V) (t : E) (Y : Finset ((E ⊕ V) ⊕ Unit)) (e : E) :
    Sum.inl e ∈ restore g t Y ↔ e = t ∨ Sum.inl (.inl e) ∈ Y := by
  by_cases he : e = t <;> by_cases h : Sum.inl (.inl t) ∈ Y <;>
    by_cases h' : Sum.inr () ∈ Y <;> simp [restore,mem_symmDiff,he,h,h']

private theorem restored_connector (g : E → V × V) (t : E) (Y : Finset ((E ⊕ V) ⊕ Unit))
    {v : V} (ha : v ≠ (g t).1) (hb : v ≠ (g t).2) :
    Sum.inr v ∈ restore g t Y ↔ Sum.inl (.inr v) ∈ Y := by
  by_cases h : Sum.inl (.inl t) ∈ Y <;> by_cases h' : Sum.inr () ∈ Y <;>
    simp [restore,mem_symmDiff,h,h',ha,hb]

private theorem restore_even (g : E → V × V) (M : V → Finset E) (t : E)
    (Y : Finset ((E ⊕ V) ⊕ Unit)) (hl : (g t).1 ≠ (g t).2)
    (h : ∀ f : V × Bool → ZMod 2,
      (∑ e ∈ Y, (f (without_link g M t e).1 + f (without_link g M t e).2)) =
        ∑ v ∈ {(halves g M (.inl t)).1,(halves g M (.inl t)).2}, f v) :
    ∀ f : V × Bool → ZMod 2,
      (∑ e ∈ restore g t Y, (f (halves g M e).1 + f (halves g M e).2)) =
        ∑ v ∈ (∅ : Finset V), f (v,false) := by
  intro f
  rw [restore_sum,sum_empty]
  have he : (halves g M (.inl t)).1 ≠ (halves g M (.inl t)).2 :=
    fun hh => hl (congrArg Prod.fst hh)
  specialize h f
  rw [sum_pair he] at h
  rw [← h]
  have hd (e : (E ⊕ V) ⊕ Unit) : halves g M
      (Sum.elim (fun i => if i = .inl t then .inr (g t).1 else i)
        (fun _ => .inr (g t).2) e) = without_link g M t e := by
    rcases e with e|_
    · simp only [Sum.elim_inl,without_link]
      split <;> rfl
    rfl
  simp only [hd,show ∀ z : ZMod 2, z+z=0 by decide]

/-- Require one edge in all rows. Prescribe all other edge counts and one pair count
at each vertex other than the two ends of the specified edge. -/
theorem fixed_edge_counts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2)
    (t : E) (b : E → ℕ) (d : V → ℕ)
    (hb : ∀ e, b e = 1 ∨ b e = 2) (hd : ∀ v, d v = 1 ∨ d v = 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧ (∀ i, t ∈ X i) ∧
      (∀ e, e ≠ t → (∑ i, if e ∈ X i then 1 else 0) = q * b e) ∧
      ∀ v, v ≠ (g t).1 → v ≠ (g t).2 →
        (∑ i, if Odd (X i ∩ M v).card then 1 else 0) = q * d v := by
  let S : Finset (V × Bool) := {(halves g M (.inl t)).1,(halves g M (.inl t)).2}
  let target : (E ⊕ V) ⊕ Unit → ℕ := Sum.elim (Sum.elim b d) (fun _ => 1)
  have hs : Even S.card := by
    rw [show S.card = 2 from card_pair (halves_loopless hl _ _)]
    decide
  have htar : ∀ i, target i = 1 ∨ target i = 2 := by
    rintro ((e|v)|_)
    · exact hb _
    · exact hd _
    exact Or.inl rfl
  obtain ⟨q,hq,Y,hp,hc⟩ := parity_counts (without_link_loopless hl)
    (without_link_three hg hl h6 hn hm t) S hs target htar
  have hrow (i) := restore_even g M t (Y i) (hl t) (hp i)
  let X (i) := univ.filter fun e => Sum.inl e ∈ restore g t (Y i)
  refine ⟨q,hq,X,?_,?_,?_,?_⟩
  · intro i f
    simpa using halves_project_edges _ g M ∅ (hrow i) f
  · intro i
    simp [X,restored_edge]
  · intro e h
    simp only [X,mem_filter,mem_univ,true_and,restored_edge,h,false_or]
    exact hc (.inl (.inl e))
  · intro v ha hb'
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hc (.inl (.inr v)))
    exact if_congr (((halves_project_pair _ ∅ (fun v => (hm v).1) (hrow i) v).symm).trans
      (restored_connector g t (Y i) ha hb')) rfl rfl

#print axioms fixed_edge_counts

end
end RailBridge.Paired
