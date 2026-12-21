import FirstGraph

/-!
# A vertex with four incident edges

Loops have no effect on cuts and parity. The star omits them.
A merge identifies the two vertices.
All edges keep their indices. Edges between the two vertices become loops.
-/

namespace RailBridge.Paired
open Finset

variable {V E Ω : Type} [Fintype E] [DecidableEq V]

def star (g : E → V × V) (v : V) : Finset E :=
  univ.filter fun e => decide ((g e).1 = v) ≠ decide ((g e).2 = v)

structure Quartic (g : E → V × V) : Prop where
  degree : ∀ v, (star g v).card = 4
  cuts : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f

abbrev Rest (v : V) := {w : V // w ≠ v}

def fold {u v : V} (h : u ≠ v) (w : V) : Rest v :=
  if hw : w = v then ⟨u,h⟩ else ⟨w,hw⟩

def merge (g : E → V × V) {u v : V} (h : u ≠ v) (e : E) : Rest v × Rest v :=
  (fold h (g e).1, fold h (g e).2)

def color (x : E → Bool) (b : Bool) : Finset E :=
  univ.filter fun e => x e = b

def Parity (g : E → V × V) (x : E → Bool) : Prop :=
  ∀ v, Even (∑ e ∈ star g v, (x e).toNat)

def diff (x y : Bool) : ℝ := if x = y then 0 else 1

noncomputable def rate [Fintype Ω] (p : Ω → ℝ) (x y : Ω → Bool) : ℝ :=
  ∑ i, p i * diff (x i) (y i)

noncomputable def sep [Fintype Ω] (p : Ω → ℝ) (x : Ω → E → Bool) (e f : E) : ℝ :=
  rate p (fun i => x i e) (fun i => x i f)

open scoped Classical in
noncomputable def loss (g : E → V × V) (x : E → Bool) (F : Finset (V × V))
    (k : V × V → ℕ) (e : V × V) : ℝ :=
  ∑ b : Bool, if FirstMiss g (color x b) F k e then (1:ℝ) else 0

/-- A distribution with a fixed order of pairs. -/
def Ordered [Fintype Ω] (g : E → V × V) (p : Ω → ℝ) (x : Ω → E → Bool) : Prop :=
  ∃ (F : Finset (V × V)) (k : V × V → ℕ), Connected id F ∧
    ∀ e ∈ F, (∑ i, p i * loss g (x i) F k e) ≤ 1/3

/-- Both colors have the same weight. The total limit is one third. -/
def ColorRank [Fintype V] [Fintype Ω] (g : E → V × V) (p : Ω → ℝ) (x : Ω → E → Bool) : Prop :=
  RankBound g (fun i : Ω × Bool => color (x i.1) i.2) (fun i => p i.1) (1/3)

/-- One pair at each vertex has separation probability two thirds.
No pair of incident edges has a higher probability. -/
def Marked [Fintype V] (g : E → V × V) : Prop :=
  ∀ A B : V → E, (∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) →
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (x : Ω → E → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Parity g (x i)) ∧ ColorRank g p x ∧
      (∀ v, sep p x (A v) (B v) = 2/3) ∧
      ∀ v, ∀ e ∈ star g v, ∀ f ∈ star g v, sep p x e f ≤ 2/3

end RailBridge.Paired

/-!
# Merge of two vertices with two edges between them

A quartic graph with more than two vertices has a maximum of two edges between two vertices.
The merge of two vertices with two edges between them keeps each vertex degree equal to four.
The merge also keeps each cut at four or more.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r s : E}

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem symm_card (A B : Finset E) :
    ((A \ B) ∪ (B \ A)).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [card_union_of_disjoint hd]
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h2
  omega

omit [Fintype V] in
private theorem pair_symm (g : E → V × V) {u v : V} (h : u ≠ v) :
    (star g u \ star g v) ∪ (star g v \ star g u) =
      univ.filter fun e =>
        decide ((g e).1 = u ∨ (g e).1 = v) ≠ decide ((g e).2 = u ∨ (g e).2 = v) := by
  ext e
  simp only [star, mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
  by_cases h1 : (g e).1 = u <;> by_cases h2 : (g e).1 = v <;>
    by_cases h3 : (g e).2 = u <;> by_cases h4 : (g e).2 = v <;>
    simp_all

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem fold_eq_u {u v : V} (h : u ≠ v) (x : V) :
    fold h x = ⟨u, h⟩ ↔ x = u ∨ x = v := by
  unfold fold
  by_cases hx : x = v <;> simp [hx, Subtype.ext_iff]

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem fold_eq_other {u v : V} (h : u ≠ v) (w : Rest v) (hw : w.val ≠ u) (x : V) :
    fold h x = w ↔ x = w.val := by
  unfold fold
  by_cases hx : x = v
  · simp [hx, Subtype.ext_iff, hw.symm, w.property.symm]
  · simp [hx, Subtype.ext_iff]

omit [Fintype V] in
/-- The cut of a pair counts each common edge zero times. The two stars count it two times. -/
theorem pair_boundary (hq : Quartic g) (h : u ≠ v) :
    boundary g (fun x => decide (x = u ∨ x = v)) + 2 * (star g u ∩ star g v).card = 8 := by
  have hsum := symm_card (star g u) (star g v)
  rw [hq.degree u, hq.degree v, pair_symm g h, card_filter] at hsum
  simpa [boundary, jump] using hsum

#print axioms pair_boundary

theorem no_extra (hq : Quartic g) (h : u ≠ v) (hn : 2 < Fintype.card V)
    (hrs : r ≠ s) (hr : r ∈ star g u ∩ star g v) (hs : s ∈ star g u ∩ star g v) :
    star g u ∩ star g v = {r,s} := by
  have hne : ((univ : Finset V) \ {u, v}).Nonempty := by
    rw [← card_pos, card_sdiff (subset_univ _), card_univ, card_pair h]
    omega
  obtain ⟨w, hw⟩ := hne
  have hwu : w ≠ u := fun heq => (mem_sdiff.mp hw).2 (by simp [heq])
  have hwv : w ≠ v := fun heq => (mem_sdiff.mp hw).2 (by simp [heq])
  let f : V → Bool := fun x => decide (x = u ∨ x = v)
  have hf : PathSubtour.Nonconstant f := ⟨u, w, by simp [f, hwu, hwv]⟩
  have hcut : 4 ≤ boundary g f := hq.cuts f hf
  have hsum : boundary g f + 2 * (star g u ∩ star g v).card = 8 := pair_boundary hq h
  have hsub : ({r, s} : Finset E) ⊆ star g u ∩ star g v := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact hr
    · rw [mem_singleton.mp he]
      exact hs
  exact (eq_of_subset_of_card_le hsub (by rw [card_pair hrs]; omega)).symm

omit [Fintype V] in
theorem merge_star (g : E → V × V) {u v : V} (h : u ≠ v) :
    star (merge g h) ⟨u,h⟩ =
      (star g u \ star g v) ∪ (star g v \ star g u) := by
  rw [pair_symm g h]
  ext e
  simp only [star, merge, mem_filter, mem_univ, true_and]
  simp [fold_eq_u h]

omit [Fintype V] [DecidableEq E] in
theorem merge_other (g : E → V × V) {u v : V} (h : u ≠ v) (w : Rest v) (hw : w.val ≠ u) :
    star (merge g h) w = star g w.val := by
  ext e
  simp only [star, merge, mem_filter, mem_univ, true_and]
  simp [fold_eq_other h w hw]

omit [Fintype V] in
theorem merge_quartic (hq : Quartic g) (h : u ≠ v) (hrs : r ≠ s)
    (hpair : star g u ∩ star g v = {r,s}) :
    Quartic (merge g h) := by
  refine ⟨?_, ?_⟩
  · intro w
    by_cases hw : w.val = u
    · have hweq : w = ⟨u, h⟩ := Subtype.ext hw
      rw [hweq, merge_star g h]
      have hsum := symm_card (star g u) (star g v)
      rw [hq.degree u, hq.degree v, hpair, card_pair hrs] at hsum
      omega
    · rw [merge_other g h w hw]
      exact hq.degree w.val
  · intro f hf
    obtain ⟨a, b, hab⟩ := hf
    have hfold : ∀ w : Rest v, fold h w.val = w := fun w => by simp [fold, w.property]
    have hnc : PathSubtour.Nonconstant (f ∘ fold h) :=
      ⟨a.val, b.val, by simpa [hfold] using hab⟩
    exact hq.cuts (f ∘ fold h) hnc

#print axioms no_extra
#print axioms merge_star
#print axioms merge_other
#print axioms merge_quartic

end RailBridge.Paired

namespace RailBridge.Paired
open Finset
open scoped Classical

variable {V E Ω : Type} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype E] [Fintype Ω]
    {g : E → V × V} {p : Ω → ℝ} {x : Ω → E → Bool}

/-- One order of pairs gives the rank bound on all partitions. -/
theorem Ordered.colorRank (ho : Ordered g p x) (hp : ∀ i, 0 ≤ p i) : ColorRank g p x := by
  obtain ⟨F, k, hc, hl⟩ := ho
  apply first_bound (g := g) (fun i : Ω × Bool => color (x i.1) i.2) (fun i => p i.1)
    (fun i => hp i.1) F k hc (by norm_num : (0:ℝ) ≤ 1/3)
  intro e he
  refine le_trans ?_ (hl e he)
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [loss, mul_sum]
  refine sum_le_sum fun b _ => ?_
  split_ifs <;> simp

#print axioms Ordered.colorRank

end RailBridge.Paired
