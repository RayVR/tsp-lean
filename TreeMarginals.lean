import GroupedRepair
import RepairLaw

/-!
# Connected sets with fixed column sums

Take a fractional table of spanning sets with integral column sums.
Use the sum of the graphic ranks on separate rows. The fibers of
the column map prescribe the multiplicities. One row can carry
a different price from the other rows.
-/

namespace RailBridge

open Finset
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    {g : E → V × V}

/-- Retain all column sums and round each row to a connected set.
The total price can only decrease. Prices can have either sign. -/
theorem round_packing (hall : Connected g univ) (m : E → ℕ) (x : I → E → ℝ)
    (hb : ∀ i e, 0 ≤ x i e ∧ x i e ≤ 1)
    (hm : ∀ e, (∑ i, x i e) = (m e : ℝ))
    (hr : ∀ i (P : Finset E), (repairRank g ∅ P : ℝ) ≤ ∑ e ∈ P, x i e)
    (w : I → E → ℝ) :
    ∃ F : I → Finset E, (∀ i, Connected g (F i)) ∧ (∀ e, copies F e = m e) ∧
      (∑ i, ∑ e ∈ F i, w i e) ≤ ∑ i, ∑ e, x i e * w i e := by
  let row (P : Finset (I × E)) (i : I) := univ.filter fun e => (i,e) ∈ P
  let r (P : Finset (I × E)) := ∑ i, repairRank g ∅ (row P i)
  have rows {M : Type} [AddCommMonoid M] (P : Finset (I × E)) (c : I × E → M) :
      (∑ p ∈ P, c p) = ∑ i, ∑ e ∈ row P i, c (i,e) := by
    have h : (∑ p ∈ P, c p) = ∑ p, if p ∈ P then c p else 0 := by simp
    rw [h,Fintype.sum_prod_type]
    simp only [row,sum_filter]
  have hs (P Q) : r P + r Q ≤ r (P ∪ Q) + r (P ∩ Q) := by
    unfold r
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hu : row (P ∪ Q) i = row P i ∪ row Q i := by ext; simp [row]
    have hi : row (P ∩ Q) i = row P i ∩ row Q i := by ext; simp [row]
    rw [hu,hi]
    exact repairRank_supermodular hall ∅ _ _
  have hx : Function.uncurry x ∈ rankSection r Prod.snd m := by
    refine ⟨fun p => hb p.1 p.2,?_,?_⟩
    · intro e
      rw [sum_filter,Fintype.sum_prod_type]
      simpa [Function.uncurry] using hm e
    intro P
    rw [rows]
    unfold r
    rw [Nat.cast_sum]
    exact sum_le_sum fun i _ => hr i _
  obtain ⟨F,hF,hc,hw⟩ := rank_round hs hx (Function.uncurry w)
  refine ⟨row F,?_,?_,?_⟩
  · intro i
    suffices h : Connected g (∅ ∪ row F i) by simpa using h
    apply connected_by_rank g ∅ hall
    intro P
    let Q := P.image (Prod.mk i)
    have hQ : row Q i = P := by ext; simp [row,Q]
    have hrank : repairRank g ∅ P ≤ r Q := by
      rw [← hQ]
      exact single_le_sum (f := fun j => repairRank g ∅ (row Q j))
        (fun _ _ => Nat.zero_le _) (mem_univ _)
    refine (Nat.cast_le.mpr hrank).trans ((hc Q).trans_eq ?_)
    rw [show Q = P.image (Prod.mk i) from rfl,sum_image (by simp [Set.InjOn])]
    simp [row]
  · intro e
    rw [← hF e,card_filter]
    rw [rows]
    simp [copies,row,sum_filter]
  rw [rows,Fintype.sum_prod_type] at hw
  exact hw

omit [DecidableEq I] in
/-- The pins carry the missing mass of the cuts after root deletion. -/
theorem pin_rank [Fintype V] [DecidableEq V] (hall : Connected g univ) (a : I → V)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (p : I → ℝ) (hp : ∑ j, p j = 2)
    (hcut : ∀ f : V → Bool, (∃ u, f u = true) →
      2 ≤ (∑ e, if f (g e).1 ≠ f (g e).2 then b e else 0) +
        ∑ j, if f (a j) then p j else 0)
    (P : Finset E) : (repairRank g ∅ P : ℝ) ≤ ∑ e ∈ P, b e := by
  rcases isEmpty_or_nonempty V with hV|hV
  · haveI : IsEmpty I := Function.isEmpty a
    simp at hp
  obtain ⟨f,hf,hr⟩ := repair_rank_labels hall ∅ P
  let Q := univ.image f
  have hclass (q : V) (hq : q ∈ Q) :
      2 ≤ (∑ e, if decide (f (g e).1 = q) ≠ decide (f (g e).2 = q) then b e else 0) +
        ∑ j, if decide (f (a j) = q) then p j else 0 := by
    obtain ⟨u,_,hu⟩ := mem_image.mp hq
    exact hcut (fun v => decide (f v = q)) ⟨u,by simp [hu]⟩
  have h := sum_le_sum hclass
  have ht : (∑ q ∈ Q, ∑ j, if decide (f (a j) = q) then p j else 0) = 2 := by
    rw [sum_comm,← hp]
    exact sum_congr rfl fun j _ => by simp [show f (a j) ∈ Q from mem_image_of_mem f (mem_univ (a j))]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,ht,sum_fiber_cuts_weighted] at h
  have hle : (∑ e, if f (g e).1 ≠ f (g e).2 then b e else 0) ≤ ∑ e ∈ P, b e := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => hb e)
    exact Classical.byContradiction fun hn => (mem_filter.mp he).2 (hf e (Or.inr hn))
  have hq : 1 ≤ Q.card := card_pos.mpr (univ_nonempty.image f)
  rw [← hr,Nat.cast_sub hq,Nat.cast_one]
  change (Q.card : ℝ) - 1 ≤ _
  linarith

#print axioms pin_rank

#print axioms round_packing

end
end RailBridge
