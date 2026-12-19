import SquareWeights
import SquareTree
import MatchTour

/-!
# A tour from a subset of squares

Each pair of `M` is a label that appears at two square corners.
A connected set of quotient squares contains a subset of squares.
The light edges on this subset and the heavy edges on the other squares make a tour with `M`.
-/

namespace FundamentalMatch

open Finset FractionalCuts

noncomputable section

/-- A connected set of quotient squares contains a subset of squares that gives a tour. -/
theorem square_switch_tour {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {v : (I × Bool × Bool) ≃ W} {M H L : W → W} {pi : W → F}
    (hs : Function.Surjective pi) (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (T : Finset I) (ht : RailBridge.Connected (squareEnds v pi) T)
    (hn : 3 ≤ Fintype.card W) (r : W) :
    ∃ S : Finset I, S ⊆ T ∧
      squareTable v M H L (fun i => if i ∈ S then 1 else 0) ∈ TourHull.points r := by
  let pairs : Finset (Finset W) := univ.image fun p => ({p, M p} : Finset W)
  let label : W → ↥pairs := fun p => ⟨{p, M p}, mem_image.mpr ⟨p, mem_univ p, rfl⟩⟩
  have hlabelM (p : W) : label (M p) = label p := by
    apply Subtype.ext
    simp [label, hM.1 p, pair_comm]
  let k : I → Bool → Bool → ↥pairs := fun i b d => label (v (i, b, d))
  have hcount : ∀ w : ↥pairs → ℕ, (∑ i, ∑ b, ∑ d, w (k i b d)) = 2 * ∑ s : ↥pairs, w s := by
    intro w
    have hsumW : (∑ i, ∑ b, ∑ d, w (k i b d)) = ∑ p : W, w (label p) := by
      have h1 : (∑ x : I × Bool × Bool, w (label (v x))) = ∑ p : W, w (label p) :=
        Equiv.sum_comp v (fun p => w (label p))
      simpa [k, Fintype.sum_prod_type] using h1
    rw [hsumW, ← sum_fiberwise_of_maps_to (g := label) (t := univ) (fun _ _ => mem_univ _),
      mul_sum]
    refine sum_congr rfl fun s _ => ?_
    obtain ⟨p₀, _, hp₀⟩ := mem_image.mp s.2
    have hfib : (univ.filter fun p : W => label p = s) = {p₀, M p₀} := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hp
        have hval : ({p, M p} : Finset W) = {p₀, M p₀} :=
          (congrArg Subtype.val hp).trans hp₀.symm
        have hmem : p ∈ ({p₀, M p₀} : Finset W) := hval ▸ mem_insert_self p {M p}
        simpa using hmem
      · rintro (rfl | rfl)
        · exact Subtype.ext hp₀
        · exact (hlabelM p₀).trans (Subtype.ext hp₀)
    calc
      ∑ p ∈ univ.filter (fun p : W => label p = s), w (label p)
          = ∑ _p ∈ univ.filter (fun p : W => label p = s), w s :=
            sum_congr rfl fun p hp => congrArg w (mem_filter.mp hp).2
      _ = ∑ _p ∈ ({p₀, M p₀} : Finset W), w s := by rw [hfib]
      _ = 2 * w s := by rw [sum_pair (Ne.symm (hM.2 p₀)), two_mul]
  have hjoined : RailBridge.SquareJoined k T := by
    intro f hrow hcol x y
    let c : W → Bool := fun p => f (label p)
    have hcM : Invariant M c := fun p => congrArg f (hlabelM p)
    have hcH : Invariant H c := by
      intro p
      obtain ⟨⟨i, b, d⟩, rfl⟩ := v.surjective p
      cases d
      · simpa [c, k, hv] using (hrow i b).symm
      · simpa [c, k, hv] using hrow i b
    have hcf : FiberConstant pi c := hc c hcM hcH
    let g : F → Bool := fun z => c (hs z).choose
    have hgp (p : W) : g (pi p) = c p := hcf _ _ (hs (pi p)).choose_spec
    have hgT : ∀ i ∈ T, g (squareEnds v pi i).1 = g (squareEnds v pi i).2 := by
      intro i hi
      simpa [squareEnds, hgp, c, k] using hcol i hi
    obtain ⟨p, _, hp⟩ := mem_image.mp x.2
    obtain ⟨q, _, hq⟩ := mem_image.mp y.2
    have hpx : label p = x := Subtype.ext hp
    have hqy : label q = y := Subtype.ext hq
    calc
      f x = c p := by dsimp [c]; rw [hpx]
      _ = g (pi p) := (hgp p).symm
      _ = g (pi q) := ht g hgT (pi p) (pi q)
      _ = c q := hgp q
      _ = f y := by dsimp [c]; rw [hqy]
  obtain ⟨S, hST, _, hconnS⟩ := RailBridge.square_tree k hcount T hjoined
  let N : W → W := fun p => if (v.symm p).1 ∈ S then L p else H p
  have hidxH (p : W) : (v.symm (H p)).1 = (v.symm p).1 := by
    obtain ⟨⟨i, b, d⟩, rfl⟩ := v.surjective p
    simp [hv]
  have hidxL (p : W) : (v.symm (L p)).1 = (v.symm p).1 := by
    obtain ⟨⟨i, b, d⟩, rfl⟩ := v.surjective p
    simp [hw]
  have hN : IsMatching N := by
    constructor
    · intro p
      by_cases hp : (v.symm p).1 ∈ S
      · simp [N, hp, hidxL, hL.1 p]
      · simp [N, hp, hidxH, hH.1 p]
    · intro p
      by_cases hp : (v.symm p).1 ∈ S
      · simpa [N, hp] using hL.2 p
      · simpa [N, hp] using hH.2 p
  have hconnN : ∀ b : W → Bool, Invariant M b → Invariant N b → GloballyConstant b := by
    intro b hbM hbN p q
    let f : ↥pairs → Bool := fun s => b (mem_image.mp s.2).choose
    have hfb (x : W) : f (label x) = b x := by
      let y := (mem_image.mp (label x).2).choose
      have hy : ({y, M y} : Finset W) = {x, M x} := (mem_image.mp (label x).2).choose_spec.2
      have hmem : y ∈ ({x, M x} : Finset W) := hy ▸ mem_insert_self y {M y}
      rcases (by simpa using hmem : y = x ∨ y = M x) with h | h
      · exact congrArg b h
      · exact (congrArg b h).trans (hbM x)
    have hfS : ∀ u ∈ (univ : Finset (I × Bool)),
        f (RailBridge.squareEnds k (fun i => decide (i ∈ S)) u).1 =
          f (RailBridge.squareEnds k (fun i => decide (i ∈ S)) u).2 := by
      rintro ⟨i, c⟩ _
      by_cases hi : i ∈ S
      · have hstep := hbN (v (i, false, c))
        simpa [RailBridge.squareEnds, k, hi, hfb, N, hw] using hstep.symm
      · have hstep := hbN (v (i, c, false))
        simpa [RailBridge.squareEnds, k, hi, hfb, N, hv] using hstep.symm
    calc
      b p = f (label p) := (hfb p).symm
      _ = f (label q) := hconnS f hfS (label p) (label q)
      _ = b q := hfb q
  have htab : squareTable v M H L (fun i => if i ∈ S then 1 else 0) =
      fun p q => (if q = M p then 1 else 0 : ℝ) + (if q = N p then 1 else 0) := by
    funext p q
    by_cases hp : (v.symm p).1 ∈ S <;> simp [squareTable, table, N, hp]
  refine ⟨S, hST, ?_⟩
  rw [htab]
  exact matching_tour_point M N hM hN hn hconnN r

/-- A feasible binary choice of light pairs must connect the quotient. -/
theorem switch_connected {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {v : (I × Bool × Bool) ≃ W} {M H L : W → W} {pi : W → F}
    (hs : Function.Surjective pi) (hMi : Internal pi M) (hHi : Internal pi H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    (S : Finset I) (hS : SubtourFeasible
      (squareTable v M H L (fun i => if i ∈ S then 1 else 0))) :
    RailBridge.Connected (squareEnds v pi) S := by
  intro g hg x y
  by_contra hxy
  have hsub := square_outer_min hs hMi hHi hv hw hS g ⟨x,y,hxy⟩
  have hzero : (∑ i : I,
      if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then
        2 * (if i ∈ S then (1 : ℝ) else 0)
      else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hg i hi]
    · simp [hi]
  linarith

#print axioms switch_connected
#print axioms square_switch_tour

end
end FundamentalMatch
