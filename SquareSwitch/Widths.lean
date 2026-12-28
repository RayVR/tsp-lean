import SquareSwitch.Average

/-!
# Cut tests with constant weights on each switch

Two units on an arbitrary switch and three on a square give a common
test for all rows. A different split allows six exits from a fixed row.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {k : ℕ} {u w : E → ℕ} {i : I} {P : Finset E}

theorem constant_rates (s : Switches g I) (k : ℕ) (a b : I → ℕ) (hk : 0 < k)
    (ha : ∀ i, a i ≤ 4*k) (hb : ∀ i, b i ≤ 3*k)
    (hc : ∀ i, a i + b i ≤ 6*k)
    (hd : ∀ i, s.Square i ∨ a i + 2*b i ≤ 6*k) :
    s.Rates k (fun e => a (s.idx e)) (fun e => b (s.idx e)) := by
  refine ⟨hk,fun _ => ha _,fun _ => hb _,?_,?_⟩
  · intro e
    have := hc (s.idx e)
    simp only [allowance]
    omega
  intro i
  rcases hd i with hq|he
  · refine .inr ⟨hq,fun A => ?_⟩
    have hx : ∑ e ∈ s.active A i, b (s.idx e) = ∑ _e ∈ s.active A i, b i :=
      sum_congr rfl fun _ he => congrArg b (mem_filter.mp (mem_inter.mp he).1).2
    have hy : ∑ e ∈ s.tile i, allowance k (fun z => a (s.idx z)) e =
        ∑ _e ∈ s.tile i, (6*k - a i) := by
      refine sum_congr rfl fun e he => ?_
      simp only [allowance,(mem_filter.mp he).2]
    rw [hx,hy,sum_const,sum_const,smul_eq_mul,smul_eq_mul,s.active_two _ _ hq,s.tile_four _ hq]
    have := hc i
    omega
  left
  intro e he'
  simp only [allowance,(mem_filter.mp he').2]
  omega

variable [Fintype V]

/-- One cut test with weight three on squares and two on any other switch. -/
theorem common_weights (s : Switches g I) (a : I → ℕ)
    (ha : ∀ i, a i ≤ 3) (hs : ∀ i, s.Square i ∨ a i ≤ 2)
    (hf : ∀ b, Wide g (fun e => a (s.idx e)) 12 (color s.first b))
    (hm : ∀ A, Wide g (fun e => a (s.idx e)) 12 (s.row A)) :
    s.WideRows := by
  refine ⟨1,_,_,s.constant_rates 1 a a (by decide) ?_ ha ?_ ?_,hf,hm⟩
  · exact fun i => (ha i).trans (by decide)
  · intro i
    have := ha i
    omega
  intro i
  exact (hs i).imp_right fun h => by omega

omit [DecidableEq E] in
private theorem eight_wide (he : Width g 8 P) : Wide g (fun _ => 3) 12 P := by
  intro U hn hu hf
  rw [sum_const,smul_eq_mul]
  have := he U hn hu hf
  omega

theorem eight (s : Switches g I) (hq : ∀ i, s.Square i)
    (hf : ∀ b, Width g 8 (color s.first b)) (hm : ∀ A, Width g 8 (s.row A)) :
    s.WideRows :=
  s.common_weights (fun _ => 3) (fun _ => le_rfl) (fun i => .inl (hq i))
    (fun b => eight_wide (hf b)) (fun A => eight_wide (hm A))

/-- A six-edge cut can miss a fixed factor if every mixed row meets every
cut below twelve. -/
theorem six_twelve (s : Switches g I) (hq : ∀ i, s.Square i)
    (hf : ∀ b, Width g 6 (color s.first b)) (hm : ∀ A, Width g 12 (s.row A)) :
    s.WideRows := by
  refine ⟨1,_,_,s.constant_rates 1 (fun _ => 4) (fun _ => 2) (by decide)
    (fun _ => le_rfl) (fun _ => by norm_num) (fun _ => by norm_num) (fun i => .inl (hq i)),?_,?_⟩
  · intro b U hn hu he
    rw [sum_const,smul_eq_mul]
    have := hf b U hn hu he
    omega
  intro A U hn hu he
  rw [sum_const,smul_eq_mul]
  have := hm A U hn hu he
  omega

/-- With squares alone, a mixed row pays at most one sixteenth per
unprotected edge. -/
theorem average [Nonempty V] [Fintype I] (s : Switches g I) (hq : ∀ i, s.Square i)
    (hg : Quartic g) (hw : ∀ A, Width g 8 (s.row A)) (P : Finset E) :
    16 * (∑ A, repairRank g (s.row A) P) ≤ Fintype.card (Finset I) * (P.card - 4) := by
  have hr := s.constant_rates 1 (fun _ => 3) (fun _ => 3) (by decide)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun i => .inl (hq i))
  have ht := hr.average hg (fun A => eight_wide (hw A)) P
  refine trim (fun A => repairRank g (s.row A) P) P.card 4 16 (by decide) ?_ ?_
  · intro A
    obtain ⟨f,hf⟩ := labels (connected_of_four_cuts hg.cuts) (s.row A) P
    have h := (hf.bound (eight_wide (hw A))).trans (sum_le_sum_of_subset
      (show P \ s.row A ⊆ P from sdiff_subset))
    rw [sum_const,smul_eq_mul] at h
    dsimp only
    omega
  simp only [allowance,sum_const,smul_eq_mul] at ht
  rw [← mul_assoc _ P.card] at ht
  dsimp only
  omega

#print axioms common_weights
#print axioms six_twelve

end Switches

end
end RailBridge.SquareSwitch
