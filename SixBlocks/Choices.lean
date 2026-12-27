import SixBlocks.Wiring
import RepairTours
import RegularGraphPoint

/-!
# A different repair edge for each complementary pair

Each local choice specifies one edge. Add it to the color that lacks it.
If this operation connects both colors in the block, the quotient
connects the global rows. No repair needs a link.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B E W F : Type} [Fintype B] [Fintype E] [Fintype W] [Fintype F]
    {a : B × Hub ≃ E × Bool} {d : F → W × W} {t : Hub → W} {k : ℕ}

variable [DecidableEq F]

/-- Each pair has one possible repair. Different pairs use distinct edges.
The first condition counts the prescribed port ends in the parity test. -/
def Choices (d : F → W × W) (t : Hub → W) (k : ℕ) : Prop :=
  ∀ x : Hub → Bool, (∃ b, (color x b).card = 2) →
    ∃ (y : Fin k → F → Bool) (e : Fin k → F), Function.Injective e ∧
      ∀ j b, (∀ f : W → ZMod 2,
        (∑ u ∈ color (y j) b, (f (d u).1 + f (d u).2)) +
          (∑ w ∈ color x b, f (t w)) = 0) ∧
        Connected d (insert (e j) (color (y j) b))

variable [DecidableEq B] [DecidableEq E]

def fixes (y : B → F → Bool) (e : B → F) (b : Bool) : Finset (NetEdge B F E) :=
  (univ.filter fun i => y i (e i) ≠ b).image fun i => Sum.inl (i,e i)

omit [Fintype W] in
theorem fixes_connect {x : E → Bool} {y : B → F → Bool} {e : B → F} {b : Bool}
    (hc : Connected (baseSix a) (color x b))
    (hi : ∀ i, Connected d (insert (e i) (color (y i) b))) :
    Connected (assembly a d t) (color (paint x y) b ∪ fixes y e b) := by
  intro f hf
  have h (i : B) (v w : W) : f (i,v) = f (i,w) := by
    refine hi i (fun u => f (i,u)) ?_ v w
    intro u hu
    apply hf (.inl (i,u))
    rcases mem_insert.mp hu with rfl|h'
    · by_cases he : y i (e i) = b
      · exact mem_union_left _ (by simp [color,paint,he])
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)
    exact mem_union_left _ (by simpa [color,paint] using h')
  let r := t (false,0)
  have hh (u) (hu : u ∈ color x b) :
      f ((baseSix a u).1,r) = f ((baseSix a u).2,r) :=
    (h _ _ _).trans ((hf (.inr u) (mem_union_left _
      (by simpa [color,paint] using hu))).trans (h _ _ _))
  rintro ⟨i,v⟩ ⟨j,w⟩
  exact (h i v r).trans ((hc (fun i => f (i,r)) hh i j).trans (h j r w))

omit [Fintype F] [Fintype E] in
theorem fix_once {e : B → Fin k → F} (he : ∀ i, Function.Injective (e i))
    (y : B → Fin k → F → Bool) (u : NetEdge B F E) :
    copies (fun j : Fin k × Bool => fixes (fun i => y i j.1) (fun i => e i j.1) j.2) u ≤
      Sum.elim (fun _ => 1) (fun _ => 0) u := by
  rw [copies,← card_filter]
  rcases u with ⟨i,v⟩|u
  · refine card_le_one.mpr ?_
    rintro ⟨j,b⟩ hj ⟨l,c⟩ hl
    simp only [mem_filter,mem_univ,true_and,fixes,mem_image,Sum.inl.injEq,Prod.mk.injEq] at hj hl
    obtain ⟨_,hb,rfl,h₁⟩ := hj
    obtain ⟨_,hc,h,h₂⟩ := hl
    subst h
    have hjl := he _ (h₁.trans h₂.symm)
    subst l
    have heq : b = c := (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ hb hc
    rw [heq]
  simp [fixes]

theorem pair_count {D : Type} [Fintype D] [DecidableEq D] (p : Fin k → D → Bool) (e : D) :
    copies (fun i : Fin k × Bool => color (p i.1) i.2) e = k := by
  have h (j : Fin k) : (∑ b : Bool, if e ∈ color (p j) b then 1 else 0 : ℕ) = 1 := by
    cases he : p j e <;> simp [color,he]
  rw [copies,Fintype.sum_prod_type]
  simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

#print axioms fixes_connect
#print axioms fix_once
#print axioms pair_count

omit [Fintype W] in
theorem Choices.rows [Nontrivial B] (hc : Choices d t k)
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    ∃ (S Z : Fin k × Bool → Finset (NetEdge B F E)),
      (∀ j, EvenState (assembly a d t) (S j)) ∧
      (∀ j, Connected (assembly a d t) (S j ∪ Z j)) ∧
      (∀ e, copies S e = k) ∧
      (∀ e, copies Z e ≤ Sum.elim (fun _ => 1) (fun _ => 0) e) := by
  obtain ⟨x,hx,hp⟩ := link_pair hd h6
  choose y e he h using fun i => hc (atPorts a x i) (hp i)
  let p j := paint x (fun i => y i j)
  refine ⟨fun j => color (p j.1) j.2,
    fun j => fixes (fun i => y i j.1) (fun i => e i j.1) j.2,
    ?_,fun j => fixes_connect (hx j.2) (fun i => (h i j.1 j.2).2),pair_count p,fix_once he y⟩
  intro j f
  unfold p
  rw [local_sum]
  exact sum_eq_zero fun i _ => (h i j.1 j.2).1 (fun u => f (i,u))

#print axioms Choices.rows

open FractionalCuts TSPRealTours

/-- The tour ratio is at most one plus two over the number of choices.
Each link retains the full saving from the two missing repair copies. -/
theorem Choices.tours [Nontrivial B] [DecidableEq W] [Nonempty W] (hc : Choices d t k)
    (hk : 0 < k) (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) (r : B × W) :
    ∃ L : Fin k × Bool → List (B × W), (∀ i, IsTour r (L i)) ∧
      ∀ c : B × W → B × W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (L i) r) +
        2 * (∑ e, c (assembly a d t (.inr e)).1 (assembly a d t (.inr e)).2) ≤
        (2 * k + 4) * objective c (graphPoint 4 (assembly a d t)) := by
  obtain ⟨S,Z,he,hc,hS,hZ⟩ := hc.rows hd h6
  let g := assembly a d t
  let b (e : NetEdge B F E) := k + 2 * Sum.elim (fun _ => 1) (fun _ => 0) e
  have hall : Connected g univ := connected_mono (hc (⟨0,hk⟩,false)) (subset_univ _)
  have hb (e) : copies S e + 2 * copies Z e ≤ b e := by
    rw [hS]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hZ e)) k
  obtain ⟨hb₁,hb₂⟩ := (repair_iff hall).mpr ⟨Z,hc,hb⟩
  obtain ⟨L,hL,hw⟩ := repair_tours r hall he hb₁ hb₂
  refine ⟨L,hL,fun c cs cz cn ct => ?_⟩
  let w (e) := c (g e).1 (g e).2
  have hh : (∑ e, (b e : ℝ) * w e) + 2 * (∑ e, w (.inr e)) =
      (k + 2 : ℝ) * ∑ e, w e := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,mul_add,add_assoc,mul_sum,mul_sum,mul_sum,
      ← sum_add_distrib]
    congr 1
    · simp [b]
    exact sum_congr rfl fun e _ => by simp [b]; ring
  refine le_trans (add_le_add_right (hw c cs cz cn ct) _) (hh.le.trans ?_)
  rw [graphPoint_cost _ _ _ cs]
  change (k + 2 : ℝ) * ∑ e, w e ≤ (2 * k + 4 : ℝ) * (2 / (4 : ℕ) * ∑ e, w e)
  norm_num
  exact le_of_eq (by ring)

#print axioms Choices.tours

end
end RailBridge.SixBlock
