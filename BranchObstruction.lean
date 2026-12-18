import SplitSpan
import TripleObstruction

/-!
# Branches in a violated cut inequality

The internal cuts cannot all lie on a path between two vertices.
The tree has three or more different internal cuts.
Each choice of copies also uses the full residue budget or more.
-/

namespace HalfCuts
open Finset FractionalCuts OddMatching
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

omit [Fintype V] in
private theorem path_two (r : V) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, S.Nonempty ∧ r ∉ S)
    (hc : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hl : L.toFinset.card ≤ 2) : ∃ a b : V, ∀ S ∈ L, across S a b = 1 := by
  rcases (show L.toFinset.card = 0 ∨ L.toFinset.card = 1 ∨ L.toFinset.card = 2
    by omega) with h | h | h
  · have hem := card_eq_zero.mp h
    refine ⟨r,r,fun S hS => ?_⟩
    have := Multiset.mem_toFinset.mpr hS
    simp [hem] at this
  · obtain ⟨A,ha⟩ := card_eq_one.mp h
    obtain ⟨⟨a,ha'⟩,hra⟩ := hm A (Multiset.mem_toFinset.mp (by simp [ha]))
    refine ⟨a,r,fun S hS => ?_⟩
    have hSA : S = A := by simpa [ha] using Multiset.mem_toFinset.mpr hS
    simp [across,hSA,ha',hra]
  obtain ⟨A,B,_,he⟩ := card_eq_two.mp h
  have ha : A ∈ L := Multiset.mem_toFinset.mp (by simp [he])
  have hb : B ∈ L := Multiset.mem_toFinset.mp (by simp [he])
  obtain ⟨⟨a,ha'⟩,hra⟩ := hm A ha
  obtain ⟨⟨b,hb'⟩,hrb⟩ := hm B hb
  have hpair (S : Finset V) (hS : S ∈ L) : S = A ∨ S = B := by
    simpa [he] using Multiset.mem_toFinset.mpr hS
  rcases hc A ha B hb with h | h | h
  · have haB := disjoint_left.mp h ha'
    have hbA := disjoint_left.mp h.symm hb'
    refine ⟨a,b,fun S hS => ?_⟩
    rcases hpair S hS with h | h <;> simp [h,across,ha',hb',haB,hbA]
  · have haB := h ha'
    refine ⟨a,r,fun S hS => ?_⟩
    rcases hpair S hS with h | h <;> simp [h,across,ha',haB,hra,hrb]
  have hbA := h hb'
  refine ⟨b,r,fun S hS => ?_⟩
  rcases hpair S hS with h | h <;> simp [h,across,hb',hbA,hra,hrb]

theorem branch_obstruction (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k) (r : V)
    (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, S.Nonempty ∧ r ∉ S)
    (hc : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (hf : objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) x <
      (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ)) :
    let g := k * ((L.card + ∑ v, q v) ⌈/⌉ k) - (L.card + ∑ v, q v)
    3 ≤ L.toFinset.card ∧
    (∀ a b, lengthSum L a b + k ≤ L.card + g) ∧
    ∀ D : Finset V, Even (Fintype.card V + D.card) →
      (∀ S ∈ L, Odd (S.card + (D ∩ S).card)) →
      ∀ B ⊆ D, D.card ≤ B.card + 2 → k ≤ g + ∑ v ∈ B, residue k (q v) := by
  have htot : (L.card + ∑ v, q v) ≤ k * ((L.card + ∑ v, q v) ⌈/⌉ k) :=
    (ceilDiv_le_iff_le_mul hk).mp le_rfl
  refine ⟨?_,fun a b => ?_,fun D hn ho B hb hd => ?_⟩
  · by_contra! hl
    obtain ⟨a,b,h⟩ := path_two r L hm hc (by omega)
    exact (not_le.mpr hf) (path_arms hx hk q L he a b h)
  · have hh := le_of_not_gt fun h => (not_le.mpr hf) (arms_span hx hk q L he a b h)
    omega
  have hh := le_of_not_gt fun h => (not_le.mpr hf) (arms_parity hx hk q L he D hn ho B hb hd h)
  omega

#print axioms branch_obstruction
end
end HalfCuts
