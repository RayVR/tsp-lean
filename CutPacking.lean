import MetricSplit
import JointRankLaw
import SubtourRows

/-!
# A cut packing at any lower bound for the subtour LP

Apply separation to the choice of a cut. The price of the cheapest cut
controls the minimum metric cost by the split theorem.
-/

namespace RailBridge.Transport
open Finset FractionalCuts HalfCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {c : V → V → ℝ} {B : ℝ}

/-- Represent each nontrivial cut by the side that excludes the root. -/
abbrev Side (r : V) := {S : Finset V // S.Nonempty ∧ r ∉ S}

omit [Fintype V] [DecidableEq V] in
private theorem side_nonempty (r : V) : Nonempty (Side r) := by
  obtain ⟨v,hv⟩ := exists_ne r
  exact ⟨⟨{v},singleton_nonempty _,by simpa using hv.symm⟩⟩

private theorem cheapest_cut (r : V)
    (hs : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hb : ∀ x, SubtourFeasible x → B ≤ objective c x)
    {w : V → V → ℝ} (hws : ∀ i j, w i j = w j i) (hwd : ∀ i, w i i = 0)
    (hwn : ∀ i j, 0 ≤ w i j) :
    ∃ S : Side r, B / 2 * cutWeight w S.val ≤ objective c w := by
  letI := side_nonempty r
  obtain ⟨S,_,hm⟩ := exists_min_image univ (fun A : Side r => cutWeight w A.val) univ_nonempty
  refine ⟨S,?_⟩
  let t := cutWeight w S.val
  have hcut (A : Finset V) (ha : A.Nonempty) (hp : A ≠ univ) : t ≤ cutWeight w A := by
    by_cases h : r ∈ A
    · rw [← cutWeight_compl hws A]
      exact hm ⟨Aᶜ,nonempty_iff_ne_empty.mpr (mt (compl_eq_empty_iff A).mp hp),
        fun he => mem_compl.mp he h⟩ (mem_univ _)
    exact hm ⟨A,ha,h⟩ (mem_univ _)
  have ht0 : 0 ≤ t := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hwn _ _
  rcases ht0.eq_or_lt with he | hpos
  · change B / 2 * t ≤ _
    rw [← he,mul_zero]
    exact mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hn _ _) (hwn _ _))
  let y (i j) := (2/t) * w i j
  have hy (i j) : y i j = y j i := by simp [y,hws i j]
  have hcut' (A : Finset V) (ha : A.Nonempty) (hp : A ≠ univ) : 2 ≤ cutWeight y A := by
    rw [← objective_delta hy,objective_comm,objective_mul,objective_comm,objective_delta hws]
    rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (hcut A ha hp) (by norm_num)
  obtain ⟨x,hx,_,hh⟩ := exists_subtourFeasible_of_cuts hy (fun i => by simp [y,hwd])
    (fun i j => mul_nonneg (by positivity) (hwn i j)) hcut'
  have he := (hb x hx).trans (hh c hs ht)
  rw [objective_comm,objective_mul,objective_comm,div_mul_eq_mul_div,le_div_iff₀ hpos] at he
  change B / 2 * t ≤ _
  linarith only [he]

/-- The prices on the cuts give a lower bound with the full edge constraints. -/
theorem cut_packing (r : V)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hB : 0 ≤ B) (hb : ∀ x, SubtourFeasible x → B ≤ objective c x) :
    ∃ p : Side r → ℝ, (∀ S, 0 ≤ p S) ∧ 2 * ∑ S, p S = B ∧
      ∀ i j, (∑ S, p S * delta S.val i j) ≤ c i j := by
  let D (S : Side r) (e : V × V) := B / 2 * delta S.val e.1 e.2
  have h (z : V × V → ℝ) (hz' : ∀ e, 0 ≤ z e) :
      ∃ S, (∑ e, D S e * z e) ≤ ∑ e, c e.1 e.2 * z e := by
    let z' (e : V × V) := if e.1 = e.2 then 0 else z e
    have he (q : V → V → ℝ) (hd : ∀ i, q i i = 0) :
        (∑ e, q e.1 e.2 * z e) = ∑ e, q e.1 e.2 * z' e := by
      refine sum_congr rfl fun e _ => ?_
      by_cases h : e.1 = e.2 <;> simp [z',h,hd]
    have hnn (e) : 0 ≤ z' e := ite_nonneg le_rfl (hz' e)
    have hsymm (i j) : edgeMass z' i j = edgeMass z' j i := add_comm _ _
    obtain ⟨S,hS⟩ := cheapest_cut r hs hn ht hb hsymm (fun i => by simp [edgeMass,z'])
      (fun i j => add_nonneg (hnn _) (hnn _))
    rw [← objective_delta hsymm,edgeMass_cost _ (delta_symm _),edgeMass_cost c hs] at hS
    refine ⟨S,?_⟩
    simp only [D,mul_assoc,← mul_sum]
    rw [he c hz,he (delta S.val) (fun i => by simp [delta])]
    exact hS
  obtain ⟨q,hq,hu,hc⟩ := load_distribution (b := fun e => c e.1 e.2) D h
  refine ⟨fun S => q S * (B/2),fun S => mul_nonneg (hq S) (by positivity),?_,?_⟩
  · rw [← sum_mul,hu,one_mul]
    ring
  intro i j
  simpa only [D,mul_assoc] using hc (i,j)

#print axioms cut_packing

end
end RailBridge.Transport
