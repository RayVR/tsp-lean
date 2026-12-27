import SixBlocks.TurnLinks

/-!
# Cuts between blocks

No assignment of the four ends at a new city is necessary in advance.
A cut that separates two blocks has at least two cities on each side.
The width bound for these cuts rules out loops on the quotient.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B D K : Type} [Fintype B] [Fintype D] [Fintype K]
    {a : B × Hub ≃ (D ⊕ K × Bool) × Bool}

section
variable {E : Type} [Fintype E] [DecidableEq B] [DecidableEq E] [Nontrivial B]

omit [Fintype B] in
theorem distinct_ports {q : B × Hub ≃ E × Bool}
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix q) f)
    (i : B) : Function.Injective (fun w => (q (i,w)).1) := by
  let U : Finset B := {i}
  let h (w : Hub) := (q (i,w)).1
  obtain ⟨j,hj⟩ := exists_ne i
  have h₁ := h6 (fun v => decide (v ∈ U)) ⟨i,j,by simp [U,hj]⟩
  rw [← root_size,root_star] at h₁
  have hs : (univ.filter fun e => decide ((baseSix q e).1 ∈ U) ≠
      decide ((baseSix q e).2 ∈ U)) ⊆ univ.image h := by
    intro e he
    obtain ⟨b,hb⟩ : ∃ b : Bool, (q.symm (e,b)).1 = i := by
      by_contra! hn
      have hv := (mem_filter.mp he).2
      simp [baseSix,U,hn] at hv
    refine mem_image.mpr ⟨(q.symm (e,b)).2,mem_univ _,?_⟩
    unfold h
    rw [← hb,Prod.mk.eta,q.apply_symm_apply]
  have hu : (univ.image h).card = (univ : Finset Hub).card :=
    le_antisymm card_image_le ((show (univ : Finset Hub).card = 6 by decide).le.trans
      (h₁.trans (card_le_card hs)))
  exact fun _ _ he => card_image_iff.mp hu (mem_univ _) (mem_univ _) he

end

variable {W F : B → Type} [∀ i, Fintype (F i)]
    {d : ∀ i, F i → W i × W i} {t : ∀ i, Hub → W i}

def block_side (f : B ⊕ K → Bool) : Sigma W ⊕ K → Bool :=
  Sum.elim (fun u => f (.inl u.1)) (fun i => f (.inr i))

theorem block_cut (a : B × Hub ≃ (D ⊕ K × Bool) × Bool)
    (d : ∀ i, F i → W i × W i) (t : ∀ i, Hub → W i) (f : B ⊕ K → Bool) :
    boundary (junctions a d t) (block_side f) = boundary (pinch (baseSix a)) f := by
  rw [boundary,boundary,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hz (e : Sigma F) :
      jump (block_side f (junctions a d t (.inl (.inl e))).1)
        (block_side f (junctions a d t (.inl (.inl e))).2) = 0 := by
    rcases e with ⟨i,e⟩
    simp [jump,block_side,junctions,pinch,varied]
  simp only [hz,sum_const_zero,zero_add]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rcases e with ⟨u,_|_⟩ <;> rfl

#print axioms distinct_ports
#print axioms block_cut

variable [DecidableEq B] [DecidableEq K] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

theorem cut_links (hs : SixCuts (junctions a d t))
    (hl : ∀ i e, (d i e).1 ≠ (d i e).2) (he : ∀ i, Nonempty (F i)) :
    ∃ p : K → Bool, ∀ f, PathSubtour.Nonconstant f →
      6 ≤ boundary (baseSix (reroute_links a p)) f := by
  apply split_links
  rintro f ⟨i,j,hij⟩
  let y : Sigma W ⊕ K → Bool := block_side f
  have h (c : Bool) : 2 ≤ (univ.filter fun v => y v = c).card := by
    obtain ⟨u,hu⟩ : ∃ u, f (.inl u) = c := by
      by_contra hn
      have h := not_exists.mp hn i
      have h' := not_exists.mp hn j
      exact hij ((by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ h h')
    obtain ⟨e⟩ := he u
    have hv : Sum.inl (β := K) (⟨u,(d u e).1⟩ : Sigma W) ≠ .inl ⟨u,(d u e).2⟩ := by
      simpa using hl u e
    exact one_lt_card.mpr ⟨.inl ⟨u,(d u e).1⟩,mem_filter.mpr ⟨mem_univ _,hu⟩,
      .inl ⟨u,(d u e).2⟩,mem_filter.mpr ⟨mem_univ _,hu⟩,hv⟩
  have h' := hs _ (h true) (by
    rw [show (univ.filter fun v => y v = true)ᶜ = univ.filter fun v => y v = false by
      ext; simp]
    exact h false)
  rw [← block_cut a d t f]
  simpa [y] using h'

#print axioms cut_links

end
end RailBridge.SixBlock
