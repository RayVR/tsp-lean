import SixBlocks.Majority
import SixBlocks.Projection
import TripleLines.Expansion

/-!
# The cut seen by the quotient

Round each block to a majority bit on the boundary. Each new change
comes from a port that disagrees with the majority. The internal
cut in that block pays for all such changes.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

omit [DecidableEq V] in
private theorem sum_fibers (l : V → I) (w : V → ℕ) :
    (∑ i, ∑ v ∈ block l i, w v) = ∑ v, w v := sum_fiberwise univ l w

theorem project_cut (hd : ∀ v, (star g v).card = 4)
    (hs : ∀ i, Separated g (block l i)) (hb : ∀ i, (border g (block l i)).card = 6)
    (f : V → Bool) :
    ∃ r : I → Bool, boundary (Prod.map l l ∘ g) r ≤ boundary g f ∧
      (boundary g f ≤ 4 → 3 * (∑ v, jump (f v) (r (l v))) ≤ boundary g f) ∧
      ∀ a : ℕ, (∀ i, (block l i).card ≤ a) →
        3 * (∑ v, jump (f v) (r (l v))) ≤ a * boundary g f := by
  choose r hr using fun i => (hs i).majority hd (hb i) f
  let P := changes g f
  let M i := (border g (block l i)).filter fun e => f (pin g (block l i) e) ≠ r i
  let A i := (block l i).filter fun v => f v ≠ r i
  let d i := (inside g (block l i) ∩ P).card
  have htot : (∑ i, d i) + (P ∩ changes g l).card = P.card := by
    simpa only [d,sum_const,smul_eq_mul,mul_one] using internal_count g l P (fun _ => (1 : ℕ))
  have hp : P.card = boundary g f := changes_bool g f
  have hle : (∑ i, d i) ≤ boundary g f := by omega
  have hall : (∑ i, (A i).card) = ∑ v, jump (f v) (r (l v)) := by
    rw [← sum_fibers l]
    refine sum_congr rfl fun i _ => ?_
    unfold A
    rw [card_filter]
    refine sum_congr rfl fun v hv => ?_
    simp [mem_block.mp hv,jump]
  refine ⟨r,?_,?_,?_⟩
  · have hsub : changes (Prod.map l l ∘ g) r ⊆ (P ∩ changes g l) ∪ univ.biUnion M := by
      intro e he
      have hr : r (l (g e).1) ≠ r (l (g e).2) := (mem_filter.mp he).2
      have hn : l (g e).1 ≠ l (g e).2 := fun h => hr (congrArg r h)
      by_cases h : f (g e).1 ≠ f (g e).2
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,
          mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
      apply mem_union_right
      by_cases hc : f (g e).1 = r (l (g e).1)
      · exact mem_biUnion.mpr ⟨l (g e).2,mem_univ _,mem_filter.mpr ⟨by simp [mem_border,hn],
          by simp [pin,hn,← not_ne_iff.mp h,hc,hr]⟩⟩
      exact mem_biUnion.mpr ⟨l (g e).1,mem_univ _,mem_filter.mpr
        ⟨by simp [mem_border,Ne.symm hn],by simp [pin,hc]⟩⟩
    have hm : (univ.biUnion M).card ≤ ∑ i, d i :=
      card_biUnion_le.trans (sum_le_sum fun i _ => (hr i).1)
    rw [← changes_bool]
    exact ((card_le_card hsub).trans (card_union_le _ _)).trans (by omega)
  · intro hsmall
    rw [← hall,mul_sum]
    refine (sum_le_sum (fun i _ => ?_)).trans hle
    have hi : d i ≤ ∑ j, d j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact (hr i).2.2 (hi.trans (hle.trans hsmall))
  intro a ha
  rw [← hall,mul_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left a hle)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (A i).eq_empty_or_nonempty with h|h
  · simp [h]
  rw [mul_comm]
  exact Nat.mul_le_mul ((card_le_card (filter_subset _ _)).trans (ha i)) ((hr i).2.1 h)

#print axioms project_cut

open Layers

/-- If each block has order at most a, an expansion bound K on
the quotient gives a bound of a times K plus a. -/
theorem expands (hd : ∀ v, (star g v).card = 4)
    (hs : ∀ i, Separated g (block l i)) (hb : ∀ i, (border g (block l i)).card = 6)
    {K a : ℕ} (ha : ∀ i, (block l i).card ≤ a)
    (hk : Expands (Prod.map l l ∘ g) K) : Expands g (a * (K + 1)) := by
  intro f
  obtain ⟨r,hq,_,hi⟩ := project_cut hd hs hb f
  obtain ⟨b,hb⟩ := hk r
  refine ⟨b,?_⟩
  have ht (v) : jump (f v) b ≤ jump (f v) (r (l v)) + jump (r (l v)) b := by
    cases f v <;> cases r (l v) <;> cases b <;> decide
  have h := sum_le_sum (s := univ) fun v _ => ht v
  rw [sum_add_distrib] at h
  have h₁ := hi a ha
  have h₂ : (∑ v, jump (r (l v)) b) ≤ a * ∑ i, jump (r i) b := by
    rw [← sum_fibers l,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have he := sum_congr (s₁ := block l i) rfl
      (f := fun v => jump (r (l v)) b) (g := fun _ => jump (r i) b)
      (fun v hv => by simp only [mem_block.mp hv])
    rw [he,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (ha i)
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ hq)))
  rw [mul_add,mul_one,add_mul,mul_assoc]
  omega

/-- A cut with at most four edges differs from a constant on at
most one vertex. Three internal changes pay for that vertex. -/
theorem small_cut (hd : ∀ v, (star g v).card = 4)
    (hs : ∀ i, Separated g (block l i)) (hb : ∀ i, (border g (block l i)).card = 6)
    (hcut : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      6 ≤ (border (Prod.map l l ∘ g) A).card)
    (f : V → Bool) (hf : boundary g f ≤ 4) :
    ∃ b, 3 * (∑ v, jump (f v) b) ≤ boundary g f := by
  obtain ⟨r,hr,hh,_⟩ := project_cut hd hs hb f
  let A := univ.filter fun i => r i = true
  have he : A = ∅ ∨ A = univ := by
    by_contra! hn
    have h := hcut A (nonempty_iff_ne_empty.mpr hn.1) hn.2
    rw [card_border_boundary,show (fun v => decide (v ∈ A)) = r by funext v; simp [A]] at h
    omega
  obtain ⟨b,hb⟩ : ∃ b : Bool, ∀ i, r i = b := by
    rcases he with h|h
    · refine ⟨false,fun i => ?_⟩
      have hx : i ∉ A := by simp [h]
      simpa [A] using hx
    exact ⟨true,fun i => (mem_filter.mp (show i ∈ A by rw [h];simp)).2⟩
  exact ⟨b,by simpa only [hb] using hh hf⟩

#print axioms expands
#print axioms small_cut

end
end RailBridge.SixBlock
