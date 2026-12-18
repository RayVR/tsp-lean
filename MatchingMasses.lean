import RailTilt
import TriangleMatching

/-!
# A perfect matching for each tour

Use one test metric for each rail.
The same tour distribution must meet all test bounds.
The weight on matchings that contain a given rail is then at most
one third plus a term that decreases with rail length.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

open TSPRealTours

variable {R : Equiv.Perm (I × Bool)}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (hs : Simple R)

variable {J : Type} [Fintype J]

include hR h4 htri hs in
theorem matching_masses (hn : 8 * Fintype.card I + 4 ≤ n)
    {r : City I n} (l : J → List (City I n)) (ht : ∀ j, IsTour r (l j))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : (∑ j, w j) = 1)
    (h : ∀ i (c : City I n → City I n → ℝ),
      (∀ x y, c x y = c y x) → (∀ x, c x x = 0) →
      (∀ x y z, c x z ≤ c x y + c y z) →
      (∀ p, c (tip n p) (tip n (R p)) = 0) →
      (∀ j (s : Fin n), c (j, s.castSucc) (j, s.succ) ≤ tilt i j) →
      (∑ j, w j * pathCost c r (l j) r) ≤ 4 / 3 * (∑ j, (n : ℝ) * tilt i j)) :
    ∃ D : J → Finset I, (∀ j, Matching R (D j)) ∧ ∀ i,
      3 * ((n : ℝ) - 2) * (∑ j, w j * if i ∈ D j then 1 else 0) ≤ n + 8 * Fintype.card I := by
  obtain ⟨B, hb, _⟩ := cheap_triangle_matching R hR h4 htri (fun _ => 0) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl)
  choose D hd hd' using fun j => tour_matching hR htri hs ⟨B, hb⟩ hn (ht j)
  refine ⟨D, hd, ?_⟩
  intro i
  have hw' (j) : 0 ≤ tilt i j := by unfold tilt; split <;> norm_num
  obtain ⟨P, c, hp, hc, hx, hz, htri', hcap, hstep⟩ :=
    route_metric (n := n) R h4 (tilt i) hw'
  have htest := h i c hx hz htri' hcap hstep
  rw [tilt_total] at htest
  have ha (j) :
      (16 * (Fintype.card I : ℝ) * n + 3 * n) * w j +
        3 * ((n : ℝ) - 2) * (w j * if i ∈ D j then 1 else 0) ≤
        3 * (w j * pathCost c r (l j) r) + (8 * Fintype.card I) * w j := by
    linarith only [mul_le_mul_of_nonneg_left (hd' j i P c hp hc) (hw j)]
  have he := sum_le_sum (s := univ) fun j _ => ha j
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hsum] at he
  linarith only [he, htest]

omit [Fintype I] in
theorem cover_exact {k : ℕ} (hj : Fintype.card J = 3 * k) (D : J → Finset I)
    (hd : ∀ j, Matching R (D j)) (h : ∀ i, (univ.filter fun j => i ∈ D j).card ≤ k) :
    ∀ i, (univ.filter fun j => i ∈ D j).card = k := by
  intro i
  let p := (i, false)
  have he : (∑ j, Hits R (D j) p) = 3 * k := by
    simp [show ∀ j, Hits R (D j) p = 1 from fun j => hd j p, hj]
  unfold Hits at he
  simp only [sum_add_distrib, ← card_filter] at he
  have h1 := h p.1
  have h2 := h (R p).1
  have h3 := h (R (R p)).1
  change (univ.filter fun j => p.1 ∈ D j).card = k
  omega

#print axioms matching_masses
#print axioms cover_exact

end
end RailBridge.Subdivision
