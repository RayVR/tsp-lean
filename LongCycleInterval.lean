import CycleInterval
import CycleScale

/-!
# The weight interval for a long cycle distribution

A distribution of nonempty cycles with large mean length gives a tour bound on the weight interval.
If a cut contains fewer than `max k 4` edges, it contains at most three.
Each cycle uses an even number of these edges.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw

/-- A distribution of nonempty cycles with large mean length gives the four-thirds bound for all light weights from the reciprocal degree to one half. -/
theorem long_cycle_interval (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    {R : Type} [Fintype R] (p : R → ℝ) (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (U : R → Finset F) (T : R → Finset I)
    (hT : ∀ s, ∀ i ∈ T s, (squareEnds v pi i).1 ∈ U s ∧ (squareEnds v pi i).2 ∈ U s)
    (htwo : ∀ s, ∀ z ∈ U s, ((T s ×ˢ (univ : Finset Bool)).filter fun x =>
      pi (v (x.1,x.2,false)) = z).card = 2)
    (hcluster : ∀ s, ∀ f : F → F,
      (∀ e ∈ T s, f (squareEnds v pi e).1 = f (squareEnds v pi e).2) →
      ∀ i ∈ U s, ∀ j ∈ U s, f i = f j)
    (hU : ∀ s, (U s).Nonempty) (hF : 4 ≤ Fintype.card F)
    (m : ℝ) (hm : 2 * (Fintype.card F : ℝ) / 3 ≤ m)
    (hmean : ∑ s, p s * ((U s).card : ℝ) = m)
    (hvert : ∀ i, (∑ s, if i ∈ U s then p s else 0) ≤ m / Fintype.card F)
    (hedge : ∀ i, (∑ s, if i ∈ T s then p s else 0) ≤
      2 * (m / Fintype.card F) * (2 / (k:ℝ) - 1 / ((max k 4 : ℕ) : ℝ)))
    (a : ℝ) (ha : 1 / (k:ℝ) ≤ a) (hu : a ≤ 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q t, c p t ≤ c p q + c q t) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (table M H L a) := by
  let d : ℕ := max k 4
  have hd : k ≤ d := le_max_left k 4
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ha0 : ∀ _ : I, 0 ≤ 2 / (k : ℝ) - 1 / (d : ℝ) := by
    intro _
    have hkd : (k : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : 1 / (d : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk0 hkd
    have h2 : 1 / (k : ℝ) ≤ 2 / (k : ℝ) := by gcongr; norm_num
    linarith
  obtain ⟨w, hw0, hw1, hγ, hbal, hcap'⟩ :=
    RailBridge.cycle_extend U T p hp hp1 hU hF m hm hmean hvert
      (fun _ => 2 / (k : ℝ) - 1 / (d : ℝ)) ha0 hedge
  refine cycle_interval hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw
    k hk hcut hsize w hw0 hw1 (fun s => Option.elim s ∅ U) (fun s => Option.elim s ∅ T)
    ?_ ?_ ?_ hγ hbal d hd ?_ ?_ a ha hu hn r c cs cz ct
  · rintro (_ | s)
    · simp
    · exact hT s
  · rintro (_ | s)
    · simp
    · exact htwo s
  · rintro (_ | s)
    · simp
    · exact hcluster s
  · intro i
    have hcap_i := hcap' i
    have heq : (4 / 3 : ℝ) * (2 / (k : ℝ) - 1 / (d : ℝ)) =
        8 / (3 * (k : ℝ)) - 4 / (3 * (d : ℝ)) := by
      field_simp
      ring
    linarith
  · intro g hg hlt s
    have h3 : (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card ≤ 3 := by
      have hkcut := hcut g hg
      dsimp only [d] at hlt
      omega
    cases s with
    | none => simp
    | some s => exact cycle_cut_three (U s) (T s) (hT s) (htwo s) g h3

#print axioms long_cycle_interval

end FundamentalMatch
