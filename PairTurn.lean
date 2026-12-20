import TurnTour
import PaletteMean

/-!
# Turn tours for two colors

Two different colors select two active slots at each fiber.
Four side choices set one side for each color.
One choice gives a tour with a cost equal to or less than the mean bound.
-/

namespace FundamentalMatch

open Finset TSPRealTours

variable {I W F K : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {M H : W → W} {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))

include hs hM hMi hHi hc hv
theorem pair_turn_tour
    (κ : (F × K) ≃ (I × Bool)) (χ : I → K)
    (hκ : ∀ z a, pi (v ((κ (z,a)).1, (κ (z,a)).2, false)) = z)
    (hχ : ∀ z a, χ (κ (z,a)).1 = a)
    (a b : K) (hab : a ≠ b) (S : Finset I)
    (hst : Disjoint S (RailBridge.palette χ (a,b)))
    (hforest : ∀ R ⊆ S, R.Nonempty → ∃ g : F → Bool,
      (∀ i ∈ RailBridge.palette χ (a,b), g (squareEnds v pi i).1 = g (squareEnds v pi i).2) ∧
      Odd (R.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hconn : RailBridge.Connected (squareEnds v pi) (S ∪ RailBridge.palette χ (a,b)))
    (r : W) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (∑ p, c p (M p)) / 2 +
      (∑ x : I × Bool, c (v (x.1,x.2,false)) (v (x.1,x.2,true))) +
      (∑ i ∈ S, ∑ d, c (v (i,false,d)) (v (i,true,d))) +
      (∑ i ∈ RailBridge.palette χ (a,b), ∑ d, c (v (i,false,d)) (v (i,true,d))) / 2 +
      ∑ z, (∑ i, ∑ j, turnFee (fun a : K => fun d => v ((κ (z,a)).1,(κ (z,a)).2,d)) c a b i j) / 4 := by
  let T : Finset I := RailBridge.palette χ (a, b)
  let A : F → I × Bool := fun z => κ (z, a)
  let B : F → I × Bool := fun z => κ (z, b)
  have hA : ∀ z, (A z).1 ∈ T ∧ pi (v ((A z).1, (A z).2, false)) = z := fun z =>
    ⟨mem_filter.mpr ⟨mem_univ _, Or.inl (hχ z a)⟩, hκ z a⟩
  have hB : ∀ z, (B z).1 ∈ T ∧ pi (v ((B z).1, (B z).2, false)) = z := fun z =>
    ⟨mem_filter.mpr ⟨mem_univ _, Or.inr (hχ z b)⟩, hκ z b⟩
  have hr : ∀ f : I × Bool → ZMod 2, (∑ i : ↥T, (f (i.val, false) + f (i.val, true))) =
      ∑ z, (f (A z) + f (B z)) := by
    intro f
    calc
      (∑ i : ↥T, (f (i.val, false) + f (i.val, true)))
          = ∑ i ∈ T, (f (i, false) + f (i, true)) :=
        Finset.sum_coe_sort T (fun i => f (i, false) + f (i, true))
      _ = ∑ i : I, (if χ i = a ∨ χ i = b then f (i, false) + f (i, true) else 0) := by
        simpa [T, RailBridge.palette] using
          Finset.sum_filter (s := (univ : Finset I)) (p := fun i => χ i = a ∨ χ i = b)
            (f := fun i => f (i, false) + f (i, true))
      _ = ∑ i : I, ∑ d : Bool, (if χ i = a ∨ χ i = b then f (i, d) else 0) := by
        refine sum_congr rfl fun i _ => ?_
        by_cases h : χ i = a ∨ χ i = b <;> simp [h, Fintype.sum_bool, add_comm]
      _ = ∑ x : I × Bool, (if χ x.1 = a ∨ χ x.1 = b then f x else 0) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ p : F × K, (if χ (κ p).1 = a ∨ χ (κ p).1 = b then f (κ p) else 0) := by
        symm
        exact Fintype.sum_equiv κ
          (fun p => if χ (κ p).1 = a ∨ χ (κ p).1 = b then f (κ p) else 0)
          (fun x => if χ x.1 = a ∨ χ x.1 = b then f x else 0)
          (fun _ => rfl)
      _ = ∑ z : F, ∑ k : K, (if k = a ∨ k = b then f (κ (z, k)) else 0) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun z _ => sum_congr rfl fun k _ => ?_
        rw [hχ z k]
      _ = ∑ z : F, (f (A z) + f (B z)) := by
        refine sum_congr rfl fun z _ => ?_
        have hsplit : ∀ k : K,
            (if k = a ∨ k = b then f (κ (z, k)) else 0) =
              (if k = a then f (κ (z, k)) else 0) + (if k = b then f (κ (z, k)) else 0) := by
          intro k
          by_cases ha : k = a
          · subst ha; simp [hab]
          · by_cases hb : k = b
            · subst hb; simp [ha]
            · simp [ha, hb]
        simp_rw [hsplit, sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]
        rfl
  let q : Bool × Bool → I → Bool := fun p e => if χ e = a then p.1 else p.2
  let tf : F → Bool → Bool → ℝ :=
    fun z i j => turnFee (fun a : K => fun d => v ((κ (z, a)).1, (κ (z, a)).2, d)) c a b i j
  let g : Bool × Bool → ℝ := fun p =>
    (∑ i : ↥T, c (v (i.val, false, q p i.val)) (v (i.val, true, q p i.val))) +
    ∑ z, tf z p.1 p.2
  obtain ⟨p, -, hp⟩ := exists_min_image (univ : Finset (Bool × Bool)) g univ_nonempty
  have hmin : g p ≤ (∑ i : Bool, ∑ j : Bool, g (i, j)) / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc
      g p * 4 = g p + g p + (g p + g p) := by ring
      _ ≤ g (true, true) + g (true, false) + (g (false, true) + g (false, false)) :=
        add_le_add (add_le_add (hp _ (mem_univ _)) (hp _ (mem_univ _)))
          (add_le_add (hp _ (mem_univ _)) (hp _ (mem_univ _)))
      _ = ∑ i : Bool, ∑ j : Bool, g (i, j) := by simp only [Fintype.sum_bool]
  have havg :
      (∑ i : Bool, ∑ j : Bool, g (i, j)) / 4 =
        (∑ i ∈ T, ∑ d, c (v (i, false, d)) (v (i, true, d))) / 2 +
        ∑ z, (∑ i, ∑ j, tf z i j) / 4 := by
    have hside :
        (∑ i : Bool, ∑ j : Bool,
          ∑ e : ↥T, c (v (e.val, false, q (i, j) e.val)) (v (e.val, true, q (i, j) e.val))) / 4 =
          (∑ e ∈ T, ∑ d, c (v (e, false, d)) (v (e, true, d))) / 2 := by
      calc
        (∑ i : Bool, ∑ j : Bool,
            ∑ e : ↥T, c (v (e.val, false, q (i, j) e.val)) (v (e.val, true, q (i, j) e.val))) / 4
            = (∑ i : Bool, ∑ e : ↥T, ∑ j : Bool,
                c (v (e.val, false, q (i, j) e.val)) (v (e.val, true, q (i, j) e.val))) / 4 := by
          congr 1
          exact sum_congr rfl fun i _ => sum_comm
        _ = (∑ e : ↥T, ∑ i : Bool, ∑ j : Bool,
              c (v (e.val, false, q (i, j) e.val)) (v (e.val, true, q (i, j) e.val))) / 4 := by
          rw [sum_comm]
        _ = (∑ e : ↥T, 2 * ∑ d : Bool, c (v (e.val, false, d)) (v (e.val, true, d))) / 4 := by
          congr 1
          refine sum_congr rfl fun e _ => ?_
          by_cases h : χ e.val = a <;> simp [q, h, Fintype.sum_bool] <;> ring
        _ = (2 * ∑ e ∈ T, ∑ d : Bool, c (v (e, false, d)) (v (e, true, d))) / 4 := by
          rw [← mul_sum, Finset.sum_coe_sort T (fun e => ∑ d : Bool, c (v (e, false, d)) (v (e, true, d)))]
        _ = (∑ e ∈ T, ∑ d : Bool, c (v (e, false, d)) (v (e, true, d))) / 2 := by
          ring
    have htf :
        (∑ i : Bool, ∑ j : Bool, ∑ z : F, tf z i j) / 4 =
          ∑ z : F, (∑ i : Bool, ∑ j : Bool, tf z i j) / 4 := by
      rw [← sum_div]
      congr 1
      calc
        (∑ i : Bool, ∑ j : Bool, ∑ z : F, tf z i j)
            = ∑ i : Bool, ∑ z : F, ∑ j : Bool, tf z i j :=
          sum_congr rfl fun i _ => sum_comm
        _ = ∑ z : F, ∑ i : Bool, ∑ j : Bool, tf z i j := sum_comm
    simp only [g, sum_add_distrib, add_div]
    rw [hside, htf]
  obtain ⟨l, hl, hcost⟩ :=
    turn_tour hs hM hMi hHi hc hv S T hst hforest hconn A B hA hB hr (q p) r c cs cz ct
  have hturn :
      (∑ z, turnFee (fun x : I × Bool => fun d => v (x.1, x.2, d)) c
        (A z) (B z) (q p (A z).1) (q p (B z).1)) =
      ∑ z, tf z p.1 p.2 := by
    refine sum_congr rfl fun z _ => ?_
    have hqa : q p (A z).1 = p.1 := by simp [q, A, hχ z a]
    have hqb : q p (B z).1 = p.2 := by simp [q, B, hχ z b, hab.symm]
    rw [hqa, hqb]
    unfold tf turnFee halfLink
    rfl
  refine ⟨l, hl, ?_⟩
  change pathCost c r l r ≤
    (∑ p, c p (M p)) / 2 +
    (∑ x : I × Bool, c (v (x.1, x.2, false)) (v (x.1, x.2, true))) +
    (∑ i ∈ S, ∑ d, c (v (i, false, d)) (v (i, true, d))) +
    (∑ i ∈ T, ∑ d, c (v (i, false, d)) (v (i, true, d))) / 2 +
    ∑ z, (∑ i, ∑ j, tf z i j) / 4
  dsimp only [g] at hmin
  linarith [hcost, hturn, hmin, havg]

#print axioms pair_turn_tour

end FundamentalMatch
