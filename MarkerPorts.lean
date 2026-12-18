import TriangleExtension
import InsertionHall

/-!
# The four ends of two exterior paths

Each path starts after one marker and ends before the other marker.
The first two positions refer to the first path. The last two refer to the second path.
If the markers are adjacent, two of the positions are internal.
-/

namespace FractionalCuts
open Finset TourCertificate
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def markerEnd (P : Equiv.Perm V) (a b : V) : Fin 4 → V :=
  ![P a, P.symm b, P b, P.symm a]

/-- The number of ends at a city with a specified label. -/
def labeledEnds (P : Equiv.Perm V) (a b : V) (f : Fin 4 → Fin 3) (i : Fin 3) (x : V) : ℕ :=
  ∑ s, if f s = i ∧ markerEnd P a b s = x then 1 else 0

omit [Fintype V] in
theorem markerEnd_count (P : Equiv.Perm V) (a b x : V) :
    (∑ s, if markerEnd P a b s = x then 1 else 0) = permEdge P a x + permEdge P b x := by
  rw [Fin.sum_univ_four]
  simp [markerEnd,permEdge,show ∀ z, P.symm z = x ↔ P x = z from
    fun _ => P.symm_apply_eq.trans eq_comm]
  omega

omit [Fintype V] in
private theorem markerEdge (P : Equiv.Perm V) (a x : V) :
    permEdge P a x = (if P a = x then 1 else 0) + (if P.symm a = x then 1 else 0) := by
  simp [permEdge,show P.symm a = x ↔ P x = a from P.symm_apply_eq.trans eq_comm]

private theorem extend_after (hn : 3 ≤ Fintype.card V) {P : Equiv.Perm V}
    (hp : P.IsCycleOn Set.univ) (a : V) :
    ∃ Q : Equiv.Perm (Option V), Q.IsCycleOn Set.univ ∧
      (∀ i j, i ≠ a → j ≠ a → permEdge Q (some i) (some j) = permEdge P i j) ∧
      ∀ x, x ≠ a →
        permEdge Q (some a) (some x) = (if P.symm a = x then 1 else 0) ∧
        permEdge Q none (some x) = (if P a = x then 1 else 0) := by
  have he : permEdge P a (P a) = 1 :=
    (permEdge_zero_or_one hn hp a (P a)).resolve_left (by simp [permEdge])
  obtain ⟨Q,hQ,hold,hnew⟩ := exists_subdivided_arc hn hp he
  refine ⟨Q,hQ,fun i j hi hj => ?_,fun x hx => ⟨?_,?_⟩⟩
  · simpa [edgeUse,hi.symm,hj.symm] using hold i j
  · have h := hold a x
    rw [markerEdge P] at h
    simp [edgeUse,hx.symm] at h
    omega
  · simpa [hx,eq_comm] using hnew x

private theorem extend_cross {P : Equiv.Perm V}
    (hp : P.IsCycleOn Set.univ) {a b : V} (hab : a ≠ b)
    (ha : P a ≠ b) (hb : P b ≠ a) :
    ∃ Q : Equiv.Perm (Option V), Q.IsCycleOn Set.univ ∧
      (∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b →
        permEdge Q (some i) (some j) = permEdge P i j) ∧
      ∀ x, x ≠ a → x ≠ b →
        permEdge Q (some a) (some x) = (if P.symm a = x then 1 else 0) ∧
        permEdge Q (some b) (some x) = (if P.symm b = x then 1 else 0) ∧
        permEdge Q none (some x) = (if P a = x then 1 else 0) + (if P b = x then 1 else 0) := by
  obtain ⟨Q,hQ,hold,hnew⟩ := triangle_extension hp hab rfl rfl ha hb
  refine ⟨Q,hQ,fun i j ia ib ja jb => ?_, fun x xa xb => ⟨?_,?_,?_⟩⟩
  · simpa [edgeUse,ia.symm,ib.symm,ja.symm,jb.symm] using hold i j
  · have h := hold a x
    rw [markerEdge P] at h
    simp [edgeUse,hab,hab.symm,xa.symm,xb.symm] at h
    omega
  · have h := hold b x
    rw [markerEdge P] at h
    simp [edgeUse,hab,hab.symm,xa.symm,xb.symm] at h
    omega
  · simpa [eq_comm] using hnew x

private theorem third_label {i j : Fin 3} (hne : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  obtain ⟨k,_,hk⟩ := exists_mem_not_mem_of_card_lt_card
    (s := ({i,j} : Finset (Fin 3))) (t := univ) (by simp [hne])
  simpa [eq_comm] using (show ∃ k, k ∉ ({i,j} : Finset (Fin 3)) from ⟨k,hk⟩)

private theorem repeated_label (f : Fin 4 → Fin 3) (hx : f 0 ≠ f 1)
    (hy : f 2 ≠ f 3) (hs : Function.Surjective f) :
    (f 0 = f 3 ∧ f 1 ≠ f 2) ∨ (f 1 = f 2 ∧ f 0 ≠ f 3) ∨
    (f 0 = f 2 ∧ f 1 ≠ f 3) ∨ (f 1 = f 3 ∧ f 0 ≠ f 2) := by
  obtain ⟨k,h0,h1⟩ := third_label hx
  obtain ⟨s,hs⟩ := hs k
  have he : ∀ x, x = f 0 ∨ x = f 1 ∨ x = k := by omega
  have h2 := he (f 2)
  have h3 := he (f 3)
  fin_cases s <;> simp at hs <;> omega

/-- Three cities replace two markers without a change to the exterior edges.
The two ends of each path need distinct labels. All three labels must occur. -/
theorem restore_labeled_ends (hn : 3 ≤ Fintype.card V) {P : Equiv.Perm V}
    (hp : P.IsCycleOn Set.univ) {a b : V} (hab : a ≠ b)
    (f : Fin 4 → Fin 3) (hx : f 0 ≠ f 1) (hy : f 2 ≠ f 3) (hs : Function.Surjective f) :
    ∃ (Q : Equiv.Perm (Option V)) (i j k : Fin 3), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      Q.IsCycleOn Set.univ ∧
      (∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b →
        permEdge Q (some u) (some v) = permEdge P u v) ∧
      ∀ t, t ≠ a → t ≠ b →
        permEdge Q (some a) (some t) = labeledEnds P a b f i t ∧
        permEdge Q (some b) (some t) = labeledEnds P a b f j t ∧
        permEdge Q none (some t) = labeledEnds P a b f k t := by
  by_cases ha : P a = b
  · obtain ⟨Q,hQ,ho,hsplit⟩ := extend_after hn hp a
    obtain ⟨k,h2,h3⟩ := third_label hy
    refine ⟨Q,f 3,f 2,k,hy.symm,h3,h2,hQ,fun u v ua _ va _ => ho u v ua va,?_⟩
    intro t ta tb
    obtain ⟨hA,hN⟩ := hsplit t ta
    have hB := ho b t hab.symm ta
    rw [markerEdge P b] at hB
    have he : P.symm b = a := P.symm_apply_eq.mpr ha.symm
    simp only [labeledEnds,Fin.sum_univ_four]
    simp [hA,hN,hB,markerEnd,ha,he,hy,hy.symm,
      ta.symm,tb.symm,h2,h3]
  by_cases hb : P b = a
  · obtain ⟨Q,hQ,ho,hsplit⟩ := extend_after hn hp b
    obtain ⟨k,h0,h1⟩ := third_label hx
    refine ⟨Q,f 0,f 1,k,hx,h0,h1,hQ,fun u v _ ub _ vb => ho u v ub vb,?_⟩
    intro t ta tb
    obtain ⟨hB,hN⟩ := hsplit t tb
    have hA := ho a t hab tb
    rw [markerEdge P a] at hA
    have he : P.symm a = b := P.symm_apply_eq.mpr hb.symm
    simp only [labeledEnds,Fin.sum_univ_four]
    simp [hA,hN,hB,markerEnd,hb,he,hx,hx.symm,
      ta.symm,tb.symm,h0,h1]
  rcases repeated_label f hx hy hs with ⟨h03,h12⟩ | ⟨h12,h03⟩ | ⟨h02,h13⟩ | ⟨h13,h02⟩
  · obtain ⟨Q,hQ,ho,hsplit⟩ := extend_after hn hp b
    rw [h03] at hx
    refine ⟨Q,f 3,f 1,f 2,hx,hy.symm,h12,hQ,fun u v _ ub _ vb => ho u v ub vb,?_⟩
    intro t ta tb
    obtain ⟨hB,hN⟩ := hsplit t tb
    have hA := ho a t hab tb
    rw [markerEdge P a] at hA
    simp only [labeledEnds,Fin.sum_univ_four]
    simp [hA,hN,hB,markerEnd,h03,hx,hx.symm,hy,hy.symm,h12,h12.symm]
  · obtain ⟨Q,hQ,ho,hsplit⟩ := extend_after hn hp a
    rw [h12] at hx
    refine ⟨Q,f 3,f 2,f 0,hy.symm,h03.symm,hx.symm,hQ,fun u v ua _ va _ => ho u v ua va,?_⟩
    intro t ta tb
    obtain ⟨hA,hN⟩ := hsplit t ta
    have hB := ho b t hab.symm ta
    rw [markerEdge P b] at hB
    simp only [labeledEnds,Fin.sum_univ_four]
    simp [hA,hN,hB,markerEnd,h12,hx,hx.symm,hy,hy.symm,h03,h03.symm]
    omega
  · obtain ⟨Q,hQ,ho,hsplit⟩ := extend_cross hp hab ha hb
    rw [h02] at hx
    refine ⟨Q,f 3,f 1,f 2,h13.symm,hy.symm,hx.symm,hQ,ho,?_⟩
    intro t ta tb
    obtain ⟨hA,hB,hN⟩ := hsplit t ta tb
    simp only [labeledEnds,Fin.sum_univ_four]
    simp [hA,hN,hB,markerEnd,h02,hx,hx.symm,hy,hy.symm,h13,h13.symm]
  · have hia : P⁻¹ a ≠ b := fun h => hb (P.symm_apply_eq.mp h).symm
    have hib : P⁻¹ b ≠ a := fun h => ha (P.symm_apply_eq.mp h).symm
    obtain ⟨Q,hQ,ho,hsplit⟩ := extend_cross hp.inv hab hia hib
    rw [h13] at hx
    refine ⟨Q,f 0,f 2,f 3,h02,hx,hy,hQ,?_,?_⟩
    · intro u v ua ub va vb
      rw [ho u v ua ub va vb,permEdge_inv]
    intro t ta tb
    obtain ⟨hA,hB,hN⟩ := hsplit t ta tb
    simp only [labeledEnds,Fin.sum_univ_four]
    simp [hA,hN,hB,markerEnd,h13,hx,hx.symm,hy,hy.symm,
      h02,h02.symm,Equiv.Perm.inv_def]
    omega

#print axioms restore_labeled_ends

end
end FractionalCuts
