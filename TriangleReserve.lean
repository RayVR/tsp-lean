import PortCuts
import TrianglePriceSum
import TriangleUniformPorts

/-!
# Remote price bound for triangle charges

A dart is in `remoteDarts R i` if its triangle has no label `i`.
A port charge is zero on each triangle that has a dart with label `i`.
On each triangle, the sum of the three charges has a maximum value of 3.
Apply `triangle_price_sum` with zero price on the two triangles at `i`.
-/

namespace CutParityLaw.Triangles
open Finset RailBridge RailBridge.Subdivision

variable {I : Type} [Fintype I] [DecidableEq I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3*k) → Finset I}

/-- The darts in triangles that have no dart with label `i`. -/
def remoteDarts (R : Equiv.Perm (I × Bool)) (i : I) : Finset (I × Bool) :=
  univ.filter fun p => p.1 ≠ i ∧ (R p).1 ≠ i ∧ (R (R p)).1 ≠ i

private lemma remote_rotate_two (htri : ∀ p, R (R (R p)) = p)
    {i : I} {p : I × Bool} (hp : p ∈ remoteDarts R i) :
    R (R p) ∈ remoteDarts R i := by
  simp only [remoteDarts, mem_filter, mem_univ, true_and] at hp ⊢
  refine ⟨hp.2.2, ?_, ?_⟩
  · simpa [htri] using hp.1
  · simpa [htri] using hp.2.1

private lemma charge_zero_of_not_remote
    (htri : ∀ p, R (R (R p)) = p) {j₀ : Fin (3*k)} (hD : Matching R (D j₀))
    {i : I} {a : I × Bool → ℕ}
    (ha : Ports.Charge univ (mark R (D j₀)) (fun p => (p.1, !p.2))
      (fun j => univ.filter fun p : I × Bool => p.1 ∈ D j) (i, false) a)
    {p : I × Bool} (hp : p ∉ remoteDarts R i) :
    a p = 0 := by
  have hroot (q : I × Bool) (hq : q.1 = i) (hm : mark R (D j₀) p = mark R (D j₀) q) :
      a p = 0 := by
    apply ha.root p (mem_univ p)
    rcases q with ⟨x, b⟩
    dsimp only at hq
    subst hq
    cases b
    · exact Or.inl hm
    · exact Or.inr hm
  simp only [remoteDarts, mem_filter, mem_univ, true_and, not_and_or, not_not] at hp
  rcases hp with h0 | h1 | h2
  · exact hroot p h0 rfl
  · exact hroot (R p) h1 (mark_rotate htri hD p).symm
  · exact hroot (R (R p)) h2 (mark_rotate_two htri hD p).symm

private lemma triangle_charge_sum_le
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    {j₀ : Fin (3*k)} (hD : Matching R (D j₀))
    {i : I} {a : I × Bool → ℕ}
    (ha : Ports.Charge univ (mark R (D j₀)) (fun p => (p.1, !p.2))
      (fun j => univ.filter fun p : I × Bool => p.1 ∈ D j) (i, false) a)
    (p : I × Bool) :
    a p + a (R p) + a (R (R p)) ≤ 3 := by
  have h01 : p ≠ R p := fun h => hR p (congrArg Prod.fst h)
  have h12 : R p ≠ R (R p) := fun h => hR (R p) (congrArg Prod.fst h)
  have h02 : p ≠ R (R p) := fun h => hR (R (R p)) (by rw [htri]; exact (congrArg Prod.fst h).symm)
  have hsub : ({p, R p, R (R p)} : Finset (I × Bool)) ⊆
      univ.filter (fun q => mark R (D j₀) q = mark R (D j₀) p) := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    simp only [mem_filter, mem_univ, true_and]
    rcases hq with rfl | rfl | rfl
    · rfl
    · exact mark_rotate htri hD p
    · exact mark_rotate_two htri hD p
  have hsum : ∑ q ∈ ({p, R p, R (R p)} : Finset (I × Bool)), a q =
      a p + a (R p) + a (R (R p)) := by
    rw [sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton]
    omega
  calc
    a p + a (R p) + a (R (R p))
        = ∑ q ∈ ({p, R p, R (R p)} : Finset (I × Bool)), a q := hsum.symm
    _ ≤ ∑ q ∈ univ.filter (fun q => mark R (D j₀) q = mark R (D j₀) p), a q :=
        sum_le_sum_of_subset hsub
    _ ≤ 3 := ha.total (mark R (D j₀) p)

/-- The total charge sum is less than or equal to `(k : ℝ) * ∑ p ∈ remoteDarts R i, w p`. -/
theorem remote_price_sum
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (j₀ : Fin (3*k)) (i : I) {a : I × Bool → ℕ}
    (ha : Ports.Charge univ (mark R (D j₀)) (fun p => (p.1, !p.2))
      (fun j => univ.filter fun p : I × Bool => p.1 ∈ D j) (i,false) a)
    (w : I × Bool → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ j, ∑ p ∈ univ.filter (fun p : I × Bool => p.1 ∈ D j),
      (a p : ℝ) * min (w p) (w (R (R p)))) ≤ (k : ℝ) * ∑ p ∈ remoteDarts R i, w p := by
  let w' : I × Bool → ℝ := fun p => if p ∈ remoteDarts R i then w p else 0
  have hw' : ∀ e, 0 ≤ w' e := by
    intro e
    dsimp only [w']
    split_ifs
    · exact hw e
    · exact le_refl 0
  have hterm (p : I × Bool) :
      (a p : ℝ) * min (w p) (w (R (R p))) = (a p : ℝ) * min (w' p) (w' (R (R p))) := by
    by_cases hp : p ∈ remoteDarts R i
    · have hp2 : R (R p) ∈ remoteDarts R i := remote_rotate_two htri hp
      simp [w', hp, hp2]
    · have ha0 : a p = 0 := charge_zero_of_not_remote htri (hd j₀) ha hp
      simp [ha0]
  have hsum : ∑ p, w' p = ∑ p ∈ remoteDarts R i, w p := by
    simp [w', sum_ite_mem]
  calc
    (∑ j, ∑ p ∈ univ.filter (fun p : I × Bool => p.1 ∈ D j),
        (a p : ℝ) * min (w p) (w (R (R p))))
        = ∑ j, ∑ p ∈ univ.filter (fun p : I × Bool => p.1 ∈ D j),
            (a p : ℝ) * min (w' p) (w' (R (R p))) := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun p _ => hterm p
    _ ≤ (k : ℝ) * ∑ p, w' p :=
        triangle_price_sum htri hfreq a (fun p => ha.bound p (mem_univ p))
          (triangle_charge_sum_le hR htri (hd j₀) ha) w' hw'
    _ = (k : ℝ) * ∑ p ∈ remoteDarts R i, w p := by rw [hsum]

#print axioms remote_price_sum

end CutParityLaw.Triangles
