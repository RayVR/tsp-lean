import TrianglePatternLift
import TriangleProjection
import TriangleDistance
import TriangleCuts

/-!
# An exact formula for the triangle metric

The minimum pattern cost on the cubic graph gives the minimum tour cost
for each uniform triangle expansion.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}
  {f : City I n → City I n → ℕ}

private theorem exists_pattern (h2 : ∀ f : I × Bool → Bool, PathSubtour.Nonconstant f →
      (∀ p, f p = f (R p)) →
      2 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card) :
    TrianglePattern R univ univ univ := by
  refine ⟨fun p => ?_, fun _ => by simp, fun _ => by simp, fun _ _ => by simp,
    fun _ _ => by simp, ?_⟩
  · simp [Hits]
  intro g hg hi p _ q _
  by_contra hpq
  have h := h2 g ⟨p,q,hpq⟩ hg
  have ha (i) := hi i (.inr (mem_univ _))
  simp [ha] at h

/-- A finite optimization on the base graph determines the tour optimum. -/
theorem triangle_pattern_optimum (hn : 0 < n)
    (hsize : 3 ≤ Fintype.card (City I n)) (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h2 : ∀ f : I × Bool → Bool, PathSubtour.Nonconstant f →
      (∀ p, f p = f (R p)) →
      2 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hx : SubtourFeasible x) (hv : Value r R x) :
    ∃ c : City I n → City I n → ℝ,
      (∀ u, c u u = 0) ∧ (∀ u v, c u v = c v u) ∧
      (∀ u v, u ≠ v → 0 < c u v) ∧
      (∀ u v w, c u w ≤ c u v + c v w) ∧
      (∀ i (s : Fin n), c (i,s.castSucc) (i,s.succ) = 1) ∧
      (∀ p, c (tip n p) (tip n (R p)) = 2) ∧
      objective c x = (Fintype.card I : ℝ) * (n + 2) ∧
      (∀ y, SubtourFeasible y → objective c x ≤ objective c y) ∧
      ∃ (D : Finset I) (A : Finset (I × Bool)) (F : Finset I) (l : List (City I n)),
        TrianglePattern R D A F ∧
        (∀ D' A' F', TrianglePattern R D' A' F' →
          D.card * n + 2 * F.card ≤ D'.card * n + 2 * F'.card) ∧
        IsTour r l ∧
        pathCost c r l r = objective c x + (D.card * n + 2 * F.card : ℕ) ∧
        ∀ a L, IsTour a L → pathCost c r l r ≤ pathCost c a L a := by
  classical
  have h4 := (triangle_cut_iff R hR htri).mp h2
  have hsep := no_two_cycle hR htri
  obtain ⟨c,hz,hs,_,hp,ht,hr,hc,hcx,hmin,hbound⟩ :=
    exists_triangle_distance hn hR hsep h4 hx hv
  have he : ∃ b : ℕ, ∃ D A F, TrianglePattern R D A F ∧ D.card * n + 2 * F.card = b :=
    ⟨_,_,_,_,exists_pattern h2,rfl⟩
  obtain ⟨D,A,F,hpat,heq⟩ := Nat.find_spec he
  have hbest (D' A' F') (h : TrianglePattern R D' A' F') :
      D.card * n + 2 * F.card ≤ D'.card * n + 2 * F'.card := by
    rw [heq]
    exact Nat.find_min' he ⟨D',A',F',h,rfl⟩
  have hlo := hbound (Fintype.card I * (n + 2) + D.card * n + 2 * F.card) (by
    intro f hf hsupp hcut
    obtain ⟨D',A',F',h,hprice⟩ :=
      triangle_projection hn hsize hR hsep htri hv hx f hf hsupp hcut
    exact le_trans (by rw [add_assoc, add_assoc]; exact Nat.add_le_add_left (hbest _ _ _ h) _)
      hprice)
  obtain ⟨l,hl,hupper⟩ := hpat.tour hn hsize htri r
  have hu := hupper c hs hz ht hr hc
  refine ⟨c,hz,hs,hp,ht,hr,hc,hcx,by rw [hcx]; exact hmin,
    D,A,F,l,hpat,hbest,hl,?_,fun a L hL => hu.trans (hlo a L hL)⟩
  rw [le_antisymm hu (hlo _ _ hl),hcx]
  push_cast
  ring

#print axioms triangle_pattern_optimum

end

end RailBridge.Subdivision
