import SplitVertex

namespace OddMatching

open Finset FractionalCuts CutObjectives
noncomputable section

def copySet {V : Type} [Fintype V] [DecidableEq V]
    (v : V) (S : Finset V) : Finset (Option V) :=
  univ.filter fun a => a.getD v ∈ S

theorem copySet_card {V : Type} [Fintype V] [DecidableEq V]
    (v : V) (S : Finset V) :
    (copySet v S).card = S.card + if v ∈ S then 1 else 0 := by
  unfold copySet
  rw [card_filter, Fintype.sum_option]
  have hsum : (∑ a : V, if a ∈ S then 1 else 0) = S.card := by
    calc
      _ = (univ.filter fun a : V => a ∈ S).card := by rw [card_filter]
      _ = S.card := by congr 1; ext a; simp
  change (if v ∈ S then 1 else 0) + (∑ a : V, if a ∈ S then 1 else 0) = _
  rw [hsum]
  by_cases hv : v ∈ S <;> simp [hv, add_comm]

theorem copySet_delta {V : Type} [Fintype V] [DecidableEq V]
    (v : V) (S : Finset V) (a b : Option V) :
    delta (copySet v S) a b = delta S (a.getD v) (b.getD v) := by
  simp [delta, copySet]

theorem edgeInd_getD {V : Type} [DecidableEq V]
    (v r s : V) (hr : r ≠ v) (hs : s ≠ v) (a b : Option V) :
    edgeInd r s (a.getD v) (b.getD v) = edgeInd (some r) (some s) a b := by
  cases a <;> cases b <;> simp [edgeInd, hr, hs, Ne.symm hr, Ne.symm hs]

theorem copy_price {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (c : V → V → ℝ) (p : V → ℝ) (S : I → Finset V) (w : I → ℝ)
    (v : V) (hcv : c v v = 0)
    (h : ∀ a b, a ≠ b →
      p a + p b + (∑ i, w i * delta (S i) a b) ≤ c a b) :
    ∀ a b : Option V, a ≠ b →
      p (a.getD v) + p (b.getD v) +
        (∑ i, w i * delta (copySet v (S i)) a b) ≤
      c (a.getD v) (b.getD v) +
        (2 * p v) * edgeInd none (some v) a b := by
  intro a b hab
  simp_rw [copySet_delta]
  cases a with
  | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some b =>
          by_cases hb : b = v
          · subst b
            simp [edgeInd, delta, hcv]
            ring_nf
            exact le_rfl
          · simpa [edgeInd, hb] using h v b (Ne.symm hb)
  | some a =>
      cases b with
      | none =>
          by_cases ha : a = v
          · subst a
            simp [edgeInd, delta, hcv]
            ring_nf
            exact le_rfl
          · simpa [edgeInd, ha] using h a v ha
      | some b =>
          have hab' : a ≠ b := by simpa using hab
          simpa [edgeInd] using h a b hab'

#print axioms copySet_card
#print axioms copySet_delta
#print axioms edgeInd_getD
#print axioms copy_price

end
end OddMatching
