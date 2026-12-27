import SixBlocks.TurnChoice

/-!
# Pairs of opposite ends at independent cities

A switch exchanges the two ends in the second group.
The minimum cut between the blocks gives one choice of switches
with minimum cut six after all the splits.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B D K : Type} [Fintype B] [Fintype D] [Fintype K]
    {a : B × Hub ≃ (D ⊕ K × Bool) × Bool}

/-- At each city use the given pairing or exchange its two second ends. -/
def ends_perm (s : K → Bool) : Equiv.Perm ((K × Bool) × Bool) :=
  Function.Involutive.toPerm
    (fun v => ((v.1.1,v.1.2 ^^ (v.2 && s v.1.1)),v.2)) (by
      rintro ⟨⟨i,t⟩,b⟩
      simp)

def reroute_links (a : B × Hub ≃ (D ⊕ K × Bool) × Bool) (s : K → Bool) :
    B × Hub ≃ (D ⊕ K × Bool) × Bool :=
  let u := Equiv.sumProdDistrib D (K × Bool) Bool
  a.trans (u.trans ((Equiv.sumCongr (Equiv.refl _) (ends_perm s)).trans u.symm)).symm

omit [Fintype B] in
theorem split_boundary (a : B × Hub ≃ (D ⊕ K × Bool) × Bool) (s : K → Bool) (f : B → Bool) :
    boundary (baseSix (reroute_links a s)) f = width a (fun i => some (s i)) f := by
  rw [width,boundary,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,add_comm]
  change jump (f (touch a i false false)) (f (touch a i (false ^^ (true && s i)) true)) +
    jump (f (touch a i true false)) (f (touch a i (true ^^ (true && s i)) true)) = _
  simp [gate]

omit [Fintype B] in
theorem least_boundary (a : B × Hub ≃ (D ⊕ K × Bool) × Bool) (f : B → Bool) :
    ∃ y : B ⊕ K → Bool, (∀ i, y (.inl i) = f i) ∧
      boundary (pinch (baseSix a)) y = width a (fun _ => none) f := by
  let x (i) (t b) := f (touch a i t b)
  have h (i) : ∃ b, fourEnds (x i) b = gate none (x i) := by
    rcases le_total (fourEnds (x i) false) (fourEnds (x i) true) with h|h
    · exact ⟨false,(min_eq_left h).symm⟩
    exact ⟨true,(min_eq_right h).symm⟩
  choose z hz using h
  refine ⟨Sum.elim f z,fun _ => rfl,?_⟩
  rw [width,boundary,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change _ = gate none (x i)
  rw [← hz i]
  simp only [Fintype.sum_bool,pinch,side,baseSix,fourEnds,x,touch,Sum.elim_inl,Sum.elim_inr,
    Bool.false_eq_true,↓reduceIte]
  omega

variable [DecidableEq B] [DecidableEq K]

theorem split_links
    (hc : ∀ f : B ⊕ K → Bool, PathSubtour.Nonconstant (f ∘ Sum.inl) →
      6 ≤ boundary (pinch (baseSix a)) f) :
    ∃ s : K → Bool, ∀ f, PathSubtour.Nonconstant f →
      6 ≤ boundary (baseSix (reroute_links a s)) f := by
  have he : EvenState (pinch (baseSix a)) univ := by
    have h := pinch_even (g := baseSix a) (x := fun _ => true) (b := true)
      (by simpa [color] using quotient_even a)
    have he : color (strands fun _ : D ⊕ K × Bool => true) true = univ := by
      ext e
      rcases e with e|⟨u,b⟩ <;> simp [strands,color]
    rwa [he] at h
  simp only [split_boundary]
  refine turn_choices (s := fun _ => none) univ (by simp) ?_
  intro f hf
  obtain ⟨y,hf',hy⟩ := least_boundary a f
  rw [← hy]
  refine ⟨hc y (by simpa only [show y ∘ Sum.inl = f from funext hf'] using hf),?_⟩
  let U := univ.filter fun v => y v = true
  have h := even_border he U
  rw [card_border_boundary] at h
  simpa [U] using h

#print axioms split_boundary
#print axioms least_boundary
#print axioms split_links

end
end RailBridge.SixBlock
