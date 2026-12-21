import MarkedSplice
import MissedRank

/-!
# Two copies of K5 with marks give a rank obstruction

Each copy of K5 has a law with three samples of equal weight. The law obeys parity,
the marks and the rank bound. Two copies share the root edges and use the same sample.
The red deficits are four, two and two. Their sum is greater than seven.
Thus the joint law fails the rank test for the partition into singletons.
-/

namespace RailBridge.Paired
namespace TwinK5
open Finset

/-! ## The single copy -/

/-- Vertex 0 is the root. Edges 0 to 3 go from the root to a, b, c, d. -/
def g5 : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- The red cycles are 0ab0, 0bdc0 and 0adc0. Red corresponds to `true`. -/
def x5 : Fin 3 → Fin 10 → Bool :=
  ![![true, true, false, false, true, false, false, false, false, false],
    ![false, true, true, false, false, false, false, false, true, true],
    ![true, false, true, false, false, false, true, false, false, true]]

noncomputable def p3 : Fin 3 → ℝ := fun _ => 1 / 3

/-- The edge to the root at each vertex. The root uses edge 0a. -/
def A5 : Fin 5 → Fin 10 := ![0, 0, 1, 2, 3]

/-- The edge to c at each vertex. Vertex c uses edge ac. The root uses edge 0b. -/
def B5 : Fin 5 → Fin 10 := ![1, 5, 7, 5, 9]

def re (j : Fin 4) : Fin 10 := ⟨j.val, by have := j.isLt; omega⟩

theorem marks_ok : ∀ v, A5 v ∈ star g5 v ∧ B5 v ∈ star g5 v ∧ A5 v ≠ B5 v := by decide

theorem k5_states : ∀ i : Fin 3, cutState (fun j => x5 i (re j)) = ![1, 3, 2] i := by decide

theorem k5_parity : ∀ i, Parity g5 (x5 i) := by
  unfold Parity
  decide

theorem sep_eq (x : Fin 3 → Fin 10 → Bool) (e f : Fin 10) :
    sep p3 x e f = ((univ.filter fun i => x i e ≠ x i f).card : ℝ) / 3 := by
  unfold sep rate
  rw [card_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x i e = x i f <;> simp [p3, diff, h]

theorem marks_count : ∀ v, (univ.filter fun i => x5 i (A5 v) ≠ x5 i (B5 v)).card = 2 := by
  decide

theorem star_count : ∀ v, ∀ e ∈ star g5 v, ∀ f ∈ star g5 v,
    (univ.filter fun i => x5 i e ≠ x5 i f).card ≤ 2 := by decide

theorem root_count : ∀ e ∈ star g5 0, ∀ f ∈ star g5 0, e ≠ f →
    (univ.filter fun i => x5 i e ≠ x5 i f).card = 2 := by decide

theorem k5_marks : ∀ v, sep p3 x5 (A5 v) (B5 v) = 2 / 3 := by
  intro v
  rw [sep_eq, marks_count v]
  norm_num

/-- Each pair of distinct root edges has separation two thirds. -/
theorem k5_root : ∀ e ∈ star g5 0, ∀ f ∈ star g5 0, e ≠ f → sep p3 x5 e f = 2 / 3 := by
  intro e he f hf hef
  rw [sep_eq, root_count e he f hf hef]
  norm_num

theorem k5_le : ∀ v, ∀ e ∈ star g5 v, ∀ f ∈ star g5 v, sep p3 x5 e f ≤ 2 / 3 := by
  intro v e he f hf
  rw [sep_eq]
  have : ((univ.filter fun i => x5 i e ≠ x5 i f).card : ℝ) ≤ 2 := by
    exact_mod_cast star_count v e he f hf
  linarith

/-! ## Rank bound on one copy -/

/-- The red isolates are c and d, then a, then b. -/
def isoK : Fin 3 → Finset (Fin 5) := ![{3, 4}, {1}, {2}]

def D5 (i : Fin 3 × Bool) : Finset (Fin 5) := if i.2 then isoK i.1 else ∅

def parTrue : Fin 3 → Fin 5 → Fin 5 := ![![0, 0, 0, 3, 4], ![0, 1, 0, 0, 2], ![0, 0, 2, 0, 1]]
def parFalse : Fin 3 → Fin 5 → Fin 5 := ![![0, 3, 3, 0, 0], ![0, 0, 1, 1, 0], ![0, 2, 0, 2, 0]]

/-- A parent in a tree of the root part of each color class. -/
def par (i : Fin 3 × Bool) : Fin 5 → Fin 5 := if i.2 then parTrue i.1 else parFalse i.1

theorem tree_ok : ∀ i : Fin 3 × Bool, ∀ w : Fin 5, w ∉ D5 i →
    par i (par i w) = 0 ∧ par i w ∉ D5 i ∧
      (par i w = w ∨ ∃ e ∈ color (x5 i.1) i.2, g5 e = (par i w, w) ∨ g5 e = (w, par i w)) := by
  decide

theorem root_eq {α : Type} (i : Fin 3 × Bool) (f : Fin 5 → α)
    (hf : ∀ e ∈ color (x5 i.1) i.2, f (g5 e).1 = f (g5 e).2) (w : Fin 5) (hw : w ∉ D5 i) :
    f w = f 0 := by
  have step : ∀ w ∉ D5 i, f w = f (par i w) := by
    intro w hw
    rcases (tree_ok i w hw).2.2 with h | ⟨e, he, h | h⟩
    · rw [h]
    · have := hf e he
      rw [h] at this
      exact this.symm
    · have := hf e he
      rw [h] at this
      exact this
  rw [step w hw, step _ (tree_ok i w hw).2.1, (tree_ok i w hw).1]

theorem k5_rank : ColorRank g5 p3 x5 := by
  classical
  apply RankBound.of_vertex
  intro h f hf hc
  let D (i : Fin 3 × Bool) := (D5 i)ᶜ
  let B (j : Fin 5) := univ.filter fun v => h v = j
  have bound (i : Fin 3 × Bool) :
      (univ.image (f i)).card - 1 ≤
        ((univ.image h).filter fun j => Disjoint (B j) (D i)).card := by
    refine (Nat.le_add_right _ _).trans (missed_parts_rank h (f i) (D i) (hc i) ?_)
    intro v hv w hw
    exact (root_eq i _ (hf i) v (mem_compl.mp hv)).trans
      (root_eq i _ (hf i) w (mem_compl.mp hw)).symm
  have each (j : Fin 5) (hj : j ∈ univ.image h) :
      (∑ i, if Disjoint (B j) (D i) then 1 else 0 : ℕ) ≤ if j = h 0 then 0 else 1 := by
    obtain ⟨v,hv⟩ : ∃ v, h v = j ∧ (j = h 0 → v = 0) := by
      by_cases he : j = h 0
      · exact ⟨0,he.symm,fun _ => rfl⟩
      obtain ⟨v,_,he'⟩ := mem_image.mp hj
      exact ⟨v,he',fun hh => (he hh).elim⟩
    have hD : ∀ v : Fin 5, (∑ i, if v ∈ D5 i then 1 else 0 : ℕ) ≤ if v = 0 then 0 else 1 :=
      by decide
    refine le_trans ?_ ((hD v).trans ?_)
    · refine sum_le_sum fun i _ => ?_
      split
      next hdis =>
        have he : v ∉ (D5 i)ᶜ :=
          fun hm => disjoint_left.mp hdis (mem_filter.mpr ⟨mem_univ _,hv.1⟩) hm
        simp [show v ∈ D5 i by simpa using he]
      next => exact Nat.zero_le _
    · by_cases he : j = h 0
      · simp [he,hv.2 he]
      · simp [he]; split <;> decide
  have hn : ∑ i, ((univ.image (f i)).card - 1) ≤ (univ.image h).card - 1 := by
    refine (sum_le_sum fun i _ => bound i).trans ?_
    simp only [card_filter]
    rw [sum_comm]
    refine (sum_le_sum each).trans ?_
    rw [← card_erase_of_mem (mem_image_of_mem h (mem_univ 0)), ← filter_ne', card_filter]
    exact sum_le_sum fun i _ => by by_cases h : i = h 0 <;> simp [h]
  have hr := (Nat.cast_le (α := ℝ)).mpr hn
  rw [Nat.cast_sum] at hr
  show ∑ i : Fin 3 × Bool, (1 / 3 : ℝ) * (((univ.image (f i)).card - 1 : ℕ) : ℝ) ≤
    (((univ.image h).card - 1 : ℕ) : ℝ) * (1 / 3)
  rw [← mul_sum]
  linarith

theorem k5_profile :
    (∀ i, 0 ≤ p3 i) ∧ (∑ i, p3 i = 1) ∧ (∀ i, Parity g5 (x5 i)) ∧ ColorRank g5 p3 x5 ∧
      (∀ v, sep p3 x5 (A5 v) (B5 v) = 2 / 3) ∧
      ∀ v, ∀ e ∈ star g5 v, ∀ f ∈ star g5 v, sep p3 x5 e f ≤ 2 / 3 :=
  ⟨fun _ => by norm_num [p3], by norm_num [p3], k5_parity, k5_rank, k5_marks, k5_le⟩

/-! ## Two copies glued at the root edges -/

abbrev W := Bool × Fin 4
abbrev EG := Fin 4 ⊕ Bool × Fin 6

/-- The nonroot edges ab, ac, ad, bc, bd, cd. -/
def inner : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def G : EG → W × W
  | .inl j => ((false, j), (true, j))
  | .inr (s, k) => ((s, (inner k).1), (s, (inner k).2))

/-- The two copies use the same sample. Thus the states agree on each root edge. -/
def X (i : Fin 3) : EG → Bool
  | .inl j => x5 i (re j)
  | .inr (_, k) => x5 i ⟨k.val + 4, by have := k.isLt; omega⟩

theorem glued_parity : ∀ i, Parity G (X i) := by
  unfold Parity
  decide

theorem glued_states : ∀ i : Fin 3, cutState (fun j => X i (.inl j)) = ![1, 3, 2] i :=
  k5_states

def isoG : Fin 3 → Finset (Fin 4) := ![{2, 3}, {0}, {1}]

/-- Each vertex without a red edge has its own label. All other vertices share `none`. -/
def FG (i : Fin 3 × Bool) (v : W) : Option W :=
  if i.2 ∧ v.2 ∈ isoG i.1 then some v else none

theorem FG_edge : ∀ i : Fin 3 × Bool, ∀ e ∈ color (X i.1) i.2,
    FG i (G e).1 = FG i (G e).2 := by decide

/-- The sum of the three deficits is eight. The limit for eight singletons is seven. -/
theorem glued_fails : ¬ ColorRank G p3 X := by
  unfold ColorRank RankBound
  intro H
  have hb := H (fun v : W => some v) FG (fun i e he => FG_edge i e he)
    (fun i u v huv => congrArg (FG i) (Option.some_injective _ huv))
  have hs : ∑ i : Fin 3 × Bool, ((univ.image (FG i)).card - 1) = 8 := by decide
  have hw : (univ.image fun v : W => some v).card - 1 = 7 := by decide
  have hr : ∑ i : Fin 3 × Bool, (1 / 3 : ℝ) * (((univ.image (FG i)).card - 1 : ℕ) : ℝ) =
      8 / 3 := by
    rw [← mul_sum, ← Nat.cast_sum, hs]
    norm_num
  have hb' : ∑ i : Fin 3 × Bool, (1 / 3 : ℝ) * (((univ.image (FG i)).card - 1 : ℕ) : ℝ) ≤
      (((univ.image fun v : W => some v).card - 1 : ℕ) : ℝ) * (1 / 3) := hb
  rw [hr, hw] at hb'
  norm_num at hb'

/-- Equality on the four ports determines the sample and its color choice. -/
theorem same_sample : ∀ i j : Fin 3, ∀ a b : Bool,
    (∀ k, (x5 i (re k) ^^ a) = (x5 j (re k) ^^ b)) → i = j ∧ a = b := by decide

/-- Even if a sample can split its mass, no coupling of the two given laws preserves the rank.
Each side may also exchange the colors in each sample. -/
theorem no_coupling {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (l r : I → Fin 3) (a b : I → Bool)
    (hl : ∀ j, ∑ i ∈ univ.filter (fun i => l i = j), w i = 1/3)
    (ha : ∀ i k, (x5 (l i) (re k) ^^ a i) = (x5 (r i) (re k) ^^ b i))
    (Y : I → EG → Bool)
    (hY : ∀ i e, Y i e = match e with
      | .inl k => x5 (l i) (re k) ^^ a i
      | .inr (false,k) => x5 (l i) ⟨k.val + 4, by omega⟩ ^^ a i
      | .inr (true,k) => x5 (r i) ⟨k.val + 4, by omega⟩ ^^ b i) :
    ¬ ColorRank G w Y := by
  intro h
  have he : (fun i e => Y i e ^^ a i) = (fun i => X (l i)) := by
    funext i e
    obtain ⟨hj,hb⟩ := same_sample _ _ _ _ (ha i)
    rcases e with k | ⟨_|_,k⟩ <;> rw [hY] <;> simp [X,← hj,← hb]
  have hf : ColorRank G w (fun i e => Y i e ^^ a i) := h.flip hw a
  rw [he] at hf
  apply glued_fails
  intro α _ u f hc hu
  have ht := hf u (fun i => f (l i.1,i.2))
    (fun i => hc (l i.1,i.2)) (fun i => hu (l i.1,i.2))
  refine le_trans (le_of_eq ?_) ht
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_fiberwise univ l]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  dsimp only [p3]
  rw [← hl j,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

#print axioms k5_profile
#print axioms k5_states
#print axioms k5_root
#print axioms glued_parity
#print axioms no_coupling

end TwinK5
end RailBridge.Paired
