import TurnTour

/-!
# Turn tours for active slot pairs

Each active fiber has two different slots in the selected set.
Four side choices set one side for each of the two classes.
One choice gives a tour with a cost equal to or less than the mean bound.
-/

namespace FundamentalMatch

open Finset TSPRealTours

variable {I W F K : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] {v : (I × Bool × Bool) ≃ W}
    {M H : W → W} {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))

include hs hM hMi hHi hc hv
theorem partial_pair_tour
    (κ : (F × K) ≃ (I × Bool))
    (hκ : ∀ z a, pi (v ((κ (z,a)).1, (κ (z,a)).2, false)) = z)
    (a b : F → K) (T : Finset I) (χ : I → Bool)
    (hT : ∀ z k, (κ (z,k)).1 ∈ T ↔ a z ≠ b z ∧ (k = a z ∨ k = b z))
    (hA : ∀ z, a z ≠ b z → χ (κ (z,a z)).1 = false)
    (hB : ∀ z, a z ≠ b z → χ (κ (z,b z)).1 = true) (S : Finset I)
    (hst : Disjoint S T)
    (hforest : ∀ R ⊆ S, R.Nonempty → ∃ g : F → Bool,
      (∀ i ∈ T, g (squareEnds v pi i).1 = g (squareEnds v pi i).2) ∧
      Odd (R.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hconn : RailBridge.Connected (squareEnds v pi) (S ∪ T))
    (r : W) (c : W → W → ℝ)
    (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (∑ p, c p (M p)) / 2 +
      (∑ x : I × Bool, c (v (x.1,x.2,false)) (v (x.1,x.2,true))) +
      (∑ i ∈ S, ∑ d, c (v (i,false,d)) (v (i,true,d))) +
      (∑ i ∈ T, ∑ d, c (v (i,false,d)) (v (i,true,d))) / 2 +
      ∑ z, if a z = b z then 0 else (∑ i, ∑ j, turnFee (fun a : K => fun d => v ((κ (z,a)).1,(κ (z,a)).2,d)) c (a z) (b z) i j) / 4 := by
  let U : Finset F := univ.filter fun z => a z ≠ b z
  let ρ : ↥U → F := Subtype.val
  let A : ↥U → I × Bool := fun z => κ (z.val, a z.val)
  let B : ↥U → I × Bool := fun z => κ (z.val, b z.val)
  have hA' : ∀ z : ↥U, (A z).1 ∈ T ∧ pi (v ((A z).1, (A z).2, false)) = ρ z := fun z =>
    ⟨(hT z.val (a z.val)).mpr ⟨(mem_filter.mp z.property).2, Or.inl rfl⟩, hκ z.val (a z.val)⟩
  have hB' : ∀ z : ↥U, (B z).1 ∈ T ∧ pi (v ((B z).1, (B z).2, false)) = ρ z := fun z =>
    ⟨(hT z.val (b z.val)).mpr ⟨(mem_filter.mp z.property).2, Or.inr rfl⟩, hκ z.val (b z.val)⟩
  have hr : ∀ f : I × Bool → ZMod 2, (∑ i : ↥T, (f (i.val, false) + f (i.val, true))) =
      ∑ z : ↥U, (f (A z) + f (B z)) := by
    intro f
    calc
      (∑ i : ↥T, (f (i.val, false) + f (i.val, true)))
          = ∑ i ∈ T, (f (i, false) + f (i, true)) :=
        Finset.sum_coe_sort T (fun i => f (i, false) + f (i, true))
      _ = ∑ i : I, (if i ∈ T then f (i, false) + f (i, true) else 0) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : I, ∑ d : Bool, (if i ∈ T then f (i, d) else 0) := by
        refine sum_congr rfl fun i _ => ?_
        by_cases h : i ∈ T <;> simp [h, Fintype.sum_bool, add_comm]
      _ = ∑ x : I × Bool, (if x.1 ∈ T then f x else 0) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ p : F × K, (if (κ p).1 ∈ T then f (κ p) else 0) := by
        symm
        exact Fintype.sum_equiv κ
          (fun p => if (κ p).1 ∈ T then f (κ p) else 0)
          (fun x => if x.1 ∈ T then f x else 0)
          (fun _ => rfl)
      _ = ∑ z : F, ∑ k : K, (if a z ≠ b z ∧ (k = a z ∨ k = b z) then f (κ (z, k)) else 0) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun z _ => sum_congr rfl fun k _ => ?_
        simp only [hT z k]
      _ = ∑ z : F, (if a z ≠ b z then f (κ (z, a z)) + f (κ (z, b z)) else 0) := by
        refine sum_congr rfl fun z _ => ?_
        by_cases hab : a z = b z
        · simp [hab]
        · rw [if_pos hab]
          have hsplit : ∀ k : K,
              (if a z ≠ b z ∧ (k = a z ∨ k = b z) then f (κ (z, k)) else 0) =
                (if k = a z then f (κ (z, k)) else 0) + (if k = b z then f (κ (z, k)) else 0) := by
            intro k
            by_cases ha : k = a z
            · subst ha; simp [hab]
            · by_cases hb : k = b z
              · subst hb; simp [hab, ha]
              · simp [ha, hb]
          simp_rw [hsplit, sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]
      _ = ∑ z ∈ U, (f (κ (z, a z)) + f (κ (z, b z))) := by
        rw [← Finset.sum_filter]
      _ = ∑ z : ↥U, (f (A z) + f (B z)) := by
        symm
        exact Finset.sum_coe_sort U (fun z => f (κ (z, a z)) + f (κ (z, b z)))
  let q : Bool × Bool → I → Bool := fun p i => if χ i then p.2 else p.1
  let tf : F → Bool → Bool → ℝ := fun z i j =>
    if a z = b z then 0
    else turnFee (fun k : K => fun d => v ((κ (z, k)).1, (κ (z, k)).2, d)) c (a z) (b z) i j
  let g : Bool × Bool → ℝ := fun p =>
    (∑ i : ↥T, c (v (i.val, false, q p i.val)) (v (i.val, true, q p i.val))) +
    ∑ z : F, tf z p.1 p.2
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
        ∑ z : F, (∑ i, ∑ j, tf z i j) / 4 := by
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
          cases h : χ e.val <;> simp [q, h, Fintype.sum_bool] <;> ring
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
  have htf_eq :
      (∑ z : F, (∑ i : Bool, ∑ j : Bool, tf z i j) / 4) =
        ∑ z : F, if a z = b z then 0 else
          (∑ i, ∑ j, turnFee (fun k : K => fun d => v ((κ (z, k)).1, (κ (z, k)).2, d))
            c (a z) (b z) i j) / 4 := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : a z = b z <;> simp [tf, h]
  obtain ⟨l, hl, hcost⟩ :=
    turn_tour hs hM hMi hHi hc hv S T hst hforest hconn ρ Subtype.val_injective
      A B hA' hB' hr (q p) r c cs cz ct
  have hturn :
      (∑ z : ↥U, turnFee (fun x : I × Bool => fun d => v (x.1, x.2, d)) c
        (A z) (B z) (q p (A z).1) (q p (B z).1)) =
      ∑ z : F, tf z p.1 p.2 := by
    calc
      (∑ z : ↥U, turnFee (fun x : I × Bool => fun d => v (x.1, x.2, d)) c
          (A z) (B z) (q p (A z).1) (q p (B z).1))
          = ∑ z : ↥U, tf z.val p.1 p.2 := by
        refine sum_congr rfl fun z _ => ?_
        have hz : a z.val ≠ b z.val := (mem_filter.mp z.property).2
        have hqa : q p (A z).1 = p.1 := by simp [q, A, hA z.val hz]
        have hqb : q p (B z).1 = p.2 := by simp [q, B, hB z.val hz]
        rw [hqa, hqb]
        simp only [tf, if_neg hz]
        unfold turnFee halfLink
        rfl
      _ = ∑ z ∈ U, tf z p.1 p.2 := Finset.sum_coe_sort U (fun z => tf z p.1 p.2)
      _ = ∑ z : F, if a z ≠ b z then tf z p.1 p.2 else 0 := Finset.sum_filter _ _
      _ = ∑ z : F, tf z p.1 p.2 := by
        refine sum_congr rfl fun z _ => ?_
        by_cases h : a z = b z <;> simp [tf, h]
  refine ⟨l, hl, ?_⟩
  dsimp only [g] at hmin
  linarith [hcost, hturn, hmin, havg, htf_eq]

#print axioms partial_pair_tour

end FundamentalMatch
