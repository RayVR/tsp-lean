import SquareSwitch.Contacts

/-!
# A signed test for the switch probabilities

For each signed cost, start with the cheaper matching at each square.
The partition inequalities pay for a set of changes that gives one cycle.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {A B : Finset I} {i : I} {e : E}

def bitVec (A : Finset I) (i : I) : ℝ := if i ∈ A then 1 else 0

def changeProb (A : Finset I) (x : I → ℝ) (i : I) := if i ∈ A then 1 - x i else x i

variable [Fintype V]

/-- In a partition into r classes, a connected row needs at least
r minus one changes at squares between classes. -/
def Pay (s : Switches g I) (x : I → ℝ) :=
  ∀ (A : Finset I) (f : V → V), (∀ e ∈ s.row A, f (g e).1 = f (g e).2) →
    (((univ.image f).card - 1 : ℕ) : ℝ) ≤ ∑ i ∈ s.contacts f, changeProb A x i

variable [Fintype I] [Nonempty V] {x : I → ℝ}

private theorem available (hg : Quartic g) (hq : ∀ i, s.Square i) (hp : s.Pay x)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (A : Finset I)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ F : Finset E, Connected g (s.row A ∪ F) ∧
      (∑ e ∈ F, w (s.idx e)) ≤ ∑ i, changeProb A x i * w i := by
  obtain ⟨j,hj,hj'⟩ := s.rep hq A
  have hi : Function.Injective j := Function.LeftInverse.injective (g := s.idx) hj
  let b (e) := if e ∈ univ.image j then changeProb A x (s.idx e) else 0
  have hb (e) : 0 ≤ b e := by
    have hu := hx (s.idx e)
    simp only [Set.mem_Icc] at hu
    unfold b changeProb
    split_ifs <;> linarith
  have hr (P : Finset E) (f : V → V)
      (hf : ∀ e, e ∈ s.row A ∨ e ∉ P → f (g e).1 = f (g e).2) :
      (((univ.image f).card - 1 : ℕ) : ℝ) ≤ ∑ e ∈ P, b e := by
    have hA := fun e he => hf e (.inl he)
    have hs : (s.contacts f).image j ⊆ P := by
      intro e he
      obtain ⟨i,hy,rfl⟩ := mem_image.mp he
      have h := hj' i
      rw [← contacts_exit hg hq hA hy] at h
      exact Classical.byContradiction fun hn => (mem_filter.mp (mem_inter.mp h).1).2 (hf _ (.inr hn))
    refine (hp A f hA).trans (le_trans (le_of_eq ?_)
      (sum_le_sum_of_subset_of_nonneg hs fun e _ _ => hb e))
    rw [sum_image hi.injOn]
    exact sum_congr rfl fun i _ => by simp [b,mem_image_of_mem j (mem_univ i),hj]
  have hpb : PartitionBounds (fun _ : Unit => g) (fun _ => s.row A) (fun _ => 1) b := by
    intro P l hl
    simpa using hr P (l ()) (hl ())
  obtain ⟨F,hc,hcost⟩ := joint_fee (fun _ => connected_of_four_cuts hg.cuts)
    (fun _ => zero_le_one) hpb (fun e => w (s.idx e)) (fun _ => hw _)
  refine ⟨F (),hc (),?_⟩
  have he : (∑ e, b e * w (s.idx e)) = ∑ i, changeProb A x i * w i := by
    simp only [b,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [sum_image hi.injOn]
    simp [hj]
  simpa only [he,Fintype.sum_unique,one_mul] using hcost

/-- The cost comparison holds for arbitrary signs. -/
theorem signed (hg : Quartic g) (hq : ∀ i, s.Square i) (hp : s.Pay x)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (c : I → ℝ) :
    ∃ B, Connected g (s.row B) ∧ (∑ i, bitVec B i * c i) ≤ ∑ i, x i * c i := by
  let A := univ.filter fun i => c i < 0
  obtain ⟨F,hc,hcost⟩ := available hg hq hp hx A (fun i => |c i|) (fun _ => abs_nonneg _)
  obtain ⟨B,hs,hB⟩ := s.connect hg hq A F hc
  have h : (∑ i ∈ A ∆ B, |c i|) ≤ ∑ i, changeProb A x i * |c i| :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans
      ((sum_image_le_of_nonneg fun _ _ => abs_nonneg _).trans hcost)
  have h₁ (i) : bitVec B i * c i =
      bitVec A i * c i + (if i ∈ A ∆ B then |c i| else 0) := by
    by_cases ha : c i < 0
    · by_cases hb : i ∈ B <;> simp [bitVec,A,mem_symmDiff,ha,hb,abs_of_neg ha]
    by_cases hb : i ∈ B <;> simp [bitVec,A,mem_symmDiff,ha,hb,abs_of_nonneg (le_of_not_gt ha)]
  have h₂ (i) : x i * c i = bitVec A i * c i + changeProb A x i * |c i| := by
    by_cases ha : c i < 0
    · simp [bitVec,A,changeProb,ha,abs_of_neg ha]; ring
    simp [bitVec,A,changeProb,ha,abs_of_nonneg (le_of_not_gt ha)]
  refine ⟨B,hB,?_⟩
  simp_rw [h₁,h₂]
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact add_le_add le_rfl h

#print axioms signed

end Switches

end
end RailBridge.SquareSwitch
