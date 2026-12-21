import ChainWalks
import TwoLegPaths
import PortChange
import UnorderedSplit

/-!
# Split covers through half-integral chains

The rotation orients the port table.
The two paths give a lift for each size of the list.
A suffix can have one external contact.
-/

namespace TightChain
open Finset FractionalCuts RailBridge RailBridge.Subdivision RailBridge.Subdivision.LineCore

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
  {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderBot (W i)]
  {x : (Σ i, W i) → (Σ i, W i) → ℝ} {R : Equiv.Perm (I × Bool)}

theorem rotation_cut
    (hw : ∀ p q, 2 * portWeight legPort x p q =
      (if R p = q then 1 else 0) + (if R q = p then 1 else 0)) (S : Finset I) :
    (boundary (fun p => (p.1,(R p).1)) (fun i => decide (i ∈ S)) : ℝ) =
      2 * cutWeight x (armUnion W S) := by
  have he : portWeight legPort x = graphPoint 4 (fun p => (p,R p)) := by
    funext p q
    have h (a b : I × Bool) :
        (∑ e, if a = e ∧ b = R e then (1:ℝ) else 0) = if R a = b then 1 else 0 := by
      simp [ite_and,eq_comm]
    unfold graphPoint
    change _ = _ * ∑ e, edgeInd e (R e) p q
    simp only [edgeInd, and_comm (a := p = R _),sum_add_distrib,h]
    push_cast
    linarith [hw p q]
  rw [← cutWeight_legPort,he,graphPoint_cut]
  have h (p : I × Bool) : decide (p ∈ univ.filter (fun p : I × Bool => p.1 ∈ S)) =
      decide (p.1 ∈ S) := by simp
  simp only [boundary,h]
  push_cast
  ring

theorem rotation_four (hx : SubtourFeasible x)
    (hw : ∀ p q, 2 * portWeight legPort x p q =
      (if R p = q then 1 else 0) + (if R q = p then 1 else 0))
    (f : I → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card := by
  let S := univ.filter fun i => f i = true
  have he (i) : decide (i ∈ S) = f i := by simp [S]
  have hm : (armUnion W S).Nonempty ∧ armUnion W S ≠ univ := by
    obtain ⟨u,v,huv⟩ := hf
    have h (i : I) : (⟨i,⊥⟩ : Σ i, W i) ∈ armUnion W S ↔ f i = true := by simp [armUnion,S]
    cases hu : f u <;> cases hv : f v <;> simp [hu,hv] at huv
    · exact ⟨⟨_,(h v).mpr hv⟩,fun hh => by have := (h u).mp (hh.symm ▸ mem_univ _); simp_all⟩
    · exact ⟨⟨_,(h u).mpr hu⟩,fun hh => by have := (h v).mp (hh.symm ▸ mem_univ _); simp_all⟩
  have hc := rotation_cut hw S
  have hh : boundary (fun p => (p.1,(R p).1)) (fun i => decide (i ∈ S)) =
      (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card := by
    simp only [boundary,he,card_filter,jump,ite_not]
  rw [hh] at hc
  have hw' : (4 : ℝ) ≤ ((univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card : ℝ) := by
    linarith [hx.subtour _ hm.1 hm.2]
  exact_mod_cast hw'

variable [∀ i, OrderTop (W i)] [∀ i, Nontrivial (W i)]

/-- Select the rotation before the list size. All edge bounds hold before shortcuts. -/
theorem chain_split_lift (hx : SubtourFeasible x)
    (hi : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2) :
    ∃ R : Equiv.Perm (I × Bool), (∀ p, p.1 ≠ (R p).1) ∧
      (∀ p q, 2 * portWeight legPort x p q =
        (if R p = q then 1 else 0) + (if R q = p then 1 else 0)) ∧
      (∀ f : I → Bool, PathSubtour.Nonconstant f →
        4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card) ∧
      ∀ k, SplitCover R k → WalkBudget x k := by
  have hu := (leg_port_reduction (c := fun _ _ => 0) hx ht
    (fun _ _ => rfl) (fun _ => rfl) (by intros; simp)).1
  obtain ⟨R,A,B,hA,hB,hR,hcost,hz⟩ := oriented_exterior legPort hx hi hu
  have hw := rotation_weights legPort hx R A B hA hB hcost
  refine ⟨R,hR,hw,rotation_four hx hw,?_⟩
  choose a ha using upper_city hA
  choose b hb using upper_city hB
  let t (i : I) (d : Bool) := if d then b i else a i
  choose P hn hp hd hi' using fun i => two_leg_paths hx hi
    (Sigma.mk i) (fun _ _ h => by cases h; rfl) (ht i) (t i)
    (contact_weight hx hA hB hz i (a i) (b i) (ha i) (hb i))
  exact fun _ => lift_split_rows hx hR hA hB hcost t ha hb hn hp hd hi'

#print axioms chain_split_lift

omit [Fintype I] in
private theorem reverse_arc {R Q : Equiv.Perm (I × Bool)}
    (h : ∀ p q, (if R p = q then (1:ℝ) else 0) + (if R q = p then 1 else 0) =
      (if Q p = q then 1 else 0) + (if Q q = p then 1 else 0))
    (p : I × Bool) (hp : Q p ≠ R p) : Q (R p) = p ∧ R (R p) ≠ p := by
  have he := h p (R p)
  rw [if_pos rfl, if_neg hp] at he
  split_ifs at he <;> norm_num at he
  constructor <;> assumption

/-- A change of orientation keeps the multiplicity of a split cover. -/
private theorem split_orientation {R Q : Equiv.Perm (I × Bool)}
    (h : ∀ p q, (if R p = q then (1:ℝ) else 0) + (if R q = p then 1 else 0) =
      (if Q p = q then 1 else 0) + (if Q q = p then 1 else 0)) (k : ℕ) :
    SplitCover R k ↔ SplitCover Q k := by
  let φ : (I × Bool) ≃ (I × Bool) := {
    toFun := fun p => if Q p = R p then p else R p
    invFun := fun p => if R p = Q p then p else Q p
    left_inv := by
      intro p
      by_cases he : Q p = R p
      · simp [he]
      obtain ⟨h₁,h₂⟩ := reverse_arc h p he
      simp [he,h₁,h₂]
    right_inv := by
      intro p
      by_cases he : R p = Q p
      · simp [he]
      obtain ⟨h₁,h₂⟩ := reverse_arc (R := Q) (Q := R) (fun a b => (h a b).symm) p he
      simp [he,h₁,h₂] }
  let g (p : I × Bool) := (p,R p)
  refine (unordered_split_cover_iff g R (Equiv.refl _) (fun e => rfl)).symm.trans
    (unordered_split_cover_iff g Q φ ?_)
  intro p
  change s((if Q p = R p then p else R p),Q (if Q p = R p then p else R p)) = s(p,R p)
  rw [Sym2.eq_iff]
  by_cases he : Q p = R p
  · simp [he]
  simp [he,(reverse_arc h p he).1]

/-- Each orientation of the port table gives the same lift with the same list size. -/
theorem walk_budget_of_chain_split (hx : SubtourFeasible x)
    (hi : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    (ht : ∀ i (w : W i), cutWeight x
      ((univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    {Q : Equiv.Perm (I × Bool)}
    (hw : ∀ p q, 2 * portWeight legPort x p q =
      (if Q p = q then 1 else 0) + (if Q q = p then 1 else 0))
    {k : ℕ} (hs : SplitCover Q k) : WalkBudget x k := by
  obtain ⟨R,_,hr,_,hl⟩ := chain_split_lift hx hi ht
  exact hl k ((split_orientation (R := R) (Q := Q)
    (fun p q => (hr p q).symm.trans (hw p q)) k).mpr hs)

#print axioms walk_budget_of_chain_split
end
end TightChain
