import SixBlocks.Wiring

/-!
# Cuts of an assembly with six ports

Round each block to a majority of its port bits. Its internal cut pays
for the change. For a cut of size less than six all majorities agree.
A change of just one majority then bounds the cost at that block.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B E W F : Type} [Fintype B] [Fintype E] [Fintype W] [Fintype F]
    {a : B × Hub ≃ E × Bool} {d : F → W × W} {t : Hub → W}

def piece (f : B × W → Bool) (i : B) (w : W) := f (i,w)

def outside (a : B × Hub ≃ E × Bool) (t : Hub → W) (f : B × W → Bool) :=
  ∑ e, jump (f (attach t (a.symm (e,false)))) (f (attach t (a.symm (e,true))))

omit [Fintype W] in
theorem cut_sum (a : B × Hub ≃ E × Bool) (d : F → W × W) (t : Hub → W)
    (f : B × W → Bool) :
    boundary (assembly a d t) f =
      (∑ i, boundary d (piece f i)) + outside a t f := by
  simp only [boundary,Fintype.sum_sum_type,Fintype.sum_prod_type,assembly,piece,outside]

omit [Fintype W] in
theorem project (a : B × Hub ≃ E × Bool) (t : Hub → W)
    (f : B × W → Bool) (r : B → Bool) :
    boundary (baseSix a) r ≤ (∑ i, minority (piece f i ∘ t) (r i)) + outside a t f := by
  let q (v : B × Hub) := jump (f (attach t v)) (r v.1)
  have h (x y u v : Bool) : jump u v ≤ (jump x u + jump y v) + jump x y := by
    revert x y u v
    decide
  change boundary (baseSix a) r ≤ (∑ i, ∑ w, q (i,w)) + outside a t f
  rw [← ends_sum a q,outside,← sum_add_distrib]
  exact sum_le_sum fun _ _ => h _ _ _ _

theorem both_sides {A : Type} [Fintype A] (u : A → Bool) (b : Bool) :
    minority u b + minority u (!b) = Fintype.card A := by
  have h (v) : jump (u v) b + jump (u v) (!b) = 1 := by
    cases u v <;> cases b <;> decide
  simp only [minority,← sum_add_distrib,h,sum_const,card_univ,smul_eq_mul,mul_one]

theorem round_block (hi : ∀ y, PathSubtour.Nonconstant y → 3 ≤ boundary d y)
    (t : Hub → W) (y : W → Bool) :
    ∃ b, minority (y ∘ t) b ≤ boundary d y ∧
      (0 < minority y b → 3 ≤ boundary d y) := by
  by_cases h : PathSubtour.Nonconstant y
  · have hs := hi _ h
    have he : minority (y ∘ t) false + minority (y ∘ t) true = 6 := both_sides _ false
    by_cases hb : minority (y ∘ t) false ≤ 3
    · exact ⟨false,hb.trans hs,fun _ => hs⟩
    exact ⟨true,by omega,fun _ => hs⟩
  let v := t (false,0)
  have hy (w) : y w = y v := Classical.byContradiction fun hn => h ⟨w,v,hn⟩
  exact ⟨y v,by simp [minority,jump,hy]⟩

open Layers

/-- The cost of a change in expansion depends only on the block size. -/
theorem assemble_expands {K h : ℕ} (he : Expands (baseSix a) K)
    (hi : ∀ y, PathSubtour.Nonconstant y → 3 ≤ boundary d y)
    (t : Hub → W) (hs : Fintype.card W ≤ 3*h) :
    Expands (assembly a d t) (Fintype.card W * K + h) := by
  intro f
  choose r hr hw using fun i => round_block hi t (piece f i)
  have hc : boundary (baseSix a) r ≤ boundary (assembly a d t) f := by
    rw [cut_sum]
    exact (project a t f r).trans (Nat.add_le_add_right (sum_le_sum fun i _ => hr i) _)
  obtain ⟨b,hb⟩ := he r
  have ha := hb.trans (Nat.mul_le_mul_left K hc)
  have h₁ (i) : minority (piece f i) (r i) ≤ h * boundary d (piece f i) := by
    by_cases h0 : minority (piece f i) (r i) = 0
    · simp [h0]
    apply le_trans _ (Nat.mul_le_mul_left h (hw i (Nat.pos_of_ne_zero h0)))
    rw [mul_comm,minority_card]
    exact (card_le_univ _).trans hs
  have h₂ (i) : minority (piece f i) b ≤
      Fintype.card W * jump (r i) b + h * boundary d (piece f i) := by
    by_cases h' : r i = b
    · simpa [jump,h'] using h₁ i
    rw [jump,if_neg h',mul_one,minority_card]
    exact (card_le_univ _).trans (Nat.le_add_right _ _)
  refine ⟨b,?_⟩
  rw [Fintype.sum_prod_type,add_mul,mul_assoc]
  apply (sum_le_sum (s := univ) fun i _ => h₂ i).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ ?_)
  rw [cut_sum]
  exact Nat.le_add_right _ _

#print axioms assemble_expands

/-- If the cut is small, test each individual block against the common
exterior bit. A block with any other bit pays at least three internally. -/
theorem below_six [Nontrivial B]
    (hc : ∀ r, PathSubtour.Nonconstant r → 6 ≤ boundary (baseSix a) r)
    (hi : ∀ y, PathSubtour.Nonconstant y → 3 ≤ boundary d y)
    (f : B × W → Bool) (hf : boundary (assembly a d t) f < 6) :
    ∃ b, ∀ i, boundary d (piece f i) + minority (piece f i ∘ t) b ≤
        boundary (assembly a d t) f ∧
      (0 < minority (piece f i) b → 3 ≤ boundary d (piece f i)) := by
  classical
  choose r hr hw using fun i => round_block hi t (piece f i)
  have he : boundary (baseSix a) r ≤ boundary (assembly a d t) f := by
    rw [cut_sum]
    exact (project a t f r).trans (Nat.add_le_add_right (sum_le_sum fun i _ => hr i) _)
  obtain ⟨z⟩ := (inferInstance : Nonempty B)
  let b := r z
  have hb (i) : r i = b :=
    Classical.byContradiction fun h => (not_le.mpr hf) ((hc r ⟨i,z,h⟩).trans he)
  simp_rw [hb] at hr hw
  refine ⟨b,fun i => ⟨?_,hw i⟩⟩
  obtain ⟨j,hj⟩ := exists_ne i
  let s (k) := if k = i then !b else b
  have hn : PathSubtour.Nonconstant s := ⟨i,j,by simp [s,hj]⟩
  have hl := (hc s hn).trans (project a t f s)
  have hm : minority (piece f i ∘ t) b + minority (piece f i ∘ t) (!b) = 6 :=
    both_sides _ _
  have hs : ∑ j ∈ univ.erase i, minority (piece f j ∘ t) (s j) ≤
      ∑ j ∈ univ.erase i, boundary d (piece f j) := by
    refine sum_le_sum fun j h => ?_
    simpa [s,(mem_erase.mp h).1] using hr j
  rw [← add_sum_erase _ _ (mem_univ i),show s i = !b by simp [s]] at hl
  rw [cut_sum,← add_sum_erase _ _ (mem_univ i)]
  omega

theorem all_bits {A : Type} [Fintype A] {y : A → Bool} {b : Bool}
    (h : minority y b = 0) (w : A) : y w = b := by
  simpa [jump] using (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h w (mem_univ _)

theorem minority_sum (f : B × W → Bool) (b) :
    minority f b = ∑ i, minority (piece f i) b := by
  simp only [minority,Fintype.sum_prod_type,piece]

theorem assemble_cuts [Nontrivial B] [DecidableEq B] [DecidableEq W]
    (hc : ∀ r, PathSubtour.Nonconstant r → 6 ≤ boundary (baseSix a) r)
    (hi : ∀ y, PathSubtour.Nonconstant y → 3 ≤ boundary d y)
    (h₁ : ∀ y b, 1 ≤ minority y b → 4 ≤ boundary d y + minority (y ∘ t) b)
    (h₂ : ∀ y b, 2 ≤ minority y b → 6 ≤ boundary d y + minority (y ∘ t) b) :
    (∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (assembly a d t) f) ∧
    SixCuts (assembly a d t) := by
  constructor
  · intro f hf
    by_contra! hn
    obtain ⟨b,hb⟩ := below_six hc hi f (by omega : boundary (assembly a d t) f < 6)
    have he (i) : minority (piece f i) b = 0 :=
      Nat.eq_zero_of_not_pos fun h => (not_le.mpr hn) ((h₁ _ _ h).trans (hb i).1)
    obtain ⟨⟨i,u⟩,⟨j,v⟩,hne⟩ := hf
    exact hne ((all_bits (he i) u).trans (all_bits (he j) v).symm)
  rw [six_iff]
  intro f hf
  by_contra! hn
  obtain ⟨b,hb⟩ := below_six hc hi f hn
  have he (i) : 3 * minority (piece f i) b ≤ boundary d (piece f i) := by
    have hm : minority (piece f i) b < 2 :=
      lt_of_not_ge fun h => (not_le.mpr hn) ((h₂ _ _ h).trans (hb i).1)
    have := (hb i).2
    omega
  have hh := sum_le_sum (s := univ) fun i _ => he i
  rw [← mul_sum,← minority_sum] at hh
  rw [cut_sum] at hn
  have := hf b
  omega

#print axioms below_six
#print axioms assemble_cuts

end
end RailBridge.SixBlock
