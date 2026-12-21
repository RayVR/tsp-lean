import PartColors
import PartRoot

/-!
# The six deficits after removal of the root

Each color pair has two edges at the root. Use their common label at the root
and count the root as one more odd part.
-/

namespace RailBridge.PairRank
open Finset Paired
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {k : E → Fin 4}

private theorem two_at_star {g : E → V × V} (hp : Proper g k) (v : V)
    (j : Fin 3) (b : Bool) : (color (cut k j) b ∩ Paired.star g v).card = 2 := by
  obtain ⟨a,ha,hs,hk⟩ := hp v
  have he : color (cut k j) b ∩ Paired.star g v =
      (Paired.star g v).filter fun e => cut k j e = b := by
    ext
    simp [color,and_comm]
  rw [he,card_filter,← hs,sum_image ha.injOn]
  simp only [cut,hk]
  fin_cases j <;> cases b <;> decide

omit [DecidableEq V] in
private theorem color_pair (j : Fin 3) (b : Bool) (p q : Fin 4)
    (h : ∀ i, pattern j.succ i = b ↔ i = p ∨ i = q) :
    color (cut k j) b = edges k p ∪ edges k q := by
  ext e
  simp [color,edges,cut,h]

variable {g : E → Option V × Option V}

omit [DecidableEq V] in
private theorem conn (ht : Triples g k) (a b c d : Fin 4)
    (h : ∀ i, i ≠ d → (i = a ∨ i = b) ∨ i = c) :
    Connected g (edges k a ∪ edges k b ∪ edges k c) := by
  apply connected_mono (ht d)
  intro e he
  simpa [edges,or_assoc] using h (k e) (mem_filter.mp he).2

variable [Fintype V] [Fintype I] [DecidableEq I]

theorem interior_deficits (hg : Quartic g) (hp : Proper g k) (ht : Triples g k)
    (r : V) {l : V → I} (hl : Function.Surjective l)
    {f : Fin 3 × Bool → V → V}
    (hf : ∀ i, Respects (interior g r) l (color (cut k i.1) i.2) (f i)) :
    (∑ i, deficit (f i)) + 1 ≤ Fintype.card I + evenCount l := by
  choose a ha hcount using fun i : Fin 3 × Bool =>
    extend_root (even_color (hp.parity i.1) hg i.2) (two_at_star hp none i.1 i.2) (hf i)
  have hs : Function.Surjective (Option.map l) := by
    rintro (_|i)
    · exact ⟨none,rfl⟩
    · obtain ⟨v,rfl⟩ := hl i
      exact ⟨some v,rfl⟩
  have hb (j : Fin 3) (b : Bool) (p q : Fin 4)
      (h : ∀ i, pattern j.succ i = b ↔ i = p ∨ i = q) :
      Respects g (Option.map l) (edges k p ∪ edges k q) (a (j,b)) := by
    rw [← color_pair j b p q h]
    exact ha (j,b)
  have h := six_deficits none hs (hp.even 0) (hp.even 1) (hp.even 2) (hp.even 3)
    (conn ht 0 1 2 3 (by decide)) (conn ht 0 1 3 2 (by decide))
    (conn ht 0 2 3 1 (by decide)) (conn ht 1 2 3 0 (by decide))
    (hb 0 true 0 1 (by decide)) (hb 1 true 0 2 (by decide)) (hb 2 true 0 3 (by decide))
    (hb 2 false 1 2 (by decide)) (hb 1 false 1 3 (by decide)) (hb 0 false 2 3 (by decide))
  simp only [hcount,Fintype.card_option,evenCount_option] at h
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [Fintype.sum_bool]
  rw [Nat.add_right_comm (Fintype.card I)] at h
  exact Nat.le_of_succ_le_succ h

#print axioms interior_deficits
end
end RailBridge.PairRank
