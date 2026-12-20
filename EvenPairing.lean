import BinaryAvoidance

/-!
# One pair at a vertex

Replace two edges at a vertex by one edge between their other ends.
Keep the second index as a loop. A mark identifies the first index.
A clean component avoids the vertex and each active marked edge.
The score counts these components. The value of `off` is one if all marks and incident edges are inactive.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

def tip (g : E → V × V) (v : V) (e : E) : V :=
  if (g e).1 = v then (g e).2 else (g e).1

def reroute (g : E → V × V) (v : V) (a b : E) (e : E) : V × V :=
  if e = a then (tip g v a, tip g v b) else if e = b then (v,v) else g e

def tie (x : E → ZMod 2) (a b : E) : E → ZMod 2 :=
  Function.update x b (x a)

def aligned (g : E → V × V) (a b : E) : Finset (E → ZMod 2) :=
  (allCycles g).filter fun x => x a = x b

def clean (g : E → V × V) (v : V) (D X : Finset E) (U : Finset V) : Prop :=
  U ∈ (clusters g X univ).parts ∧ v ∉ U ∧ ∀ e ∈ D ∩ X, (g e).1 ∉ U

def score (g : E → V × V) (v : V) (D X : Finset E) : ℝ := by
  classical
  exact ((univ.filter (clean g v D X)).card : ℝ)

def off (g : E → V × V) (v : V) (D X : Finset E) : ℝ :=
  if Disjoint X (D ∪ border g {v}) then 1 else 0

def average (g : E → V × V) (F : Finset E → ℝ) : ℝ :=
  (∑ x ∈ allCycles g, F (selected x)) / ((allCycles g).card : ℝ)

def demand (r : V) (k : V → ℕ) (A : Finset V) : ℕ :=
  univ.sup fun w => if (w ∈ A ↔ r ∈ A) then 0 else k w

def supports (g : E → V × V) (r : V) (k : V → ℕ) : Prop :=
  ∀ A : Finset V, 2 * demand r k A ≤ (border g A).card ∧ Even (border g A).card

omit [Fintype V] [DecidableEq E] in
theorem tip_edge (ha : a ∈ border g {v}) :
    tip g v a ≠ v ∧ (g a = (v, tip g v a) ∨ g a = (tip g v a, v)) := by
  simp only [mem_border, mem_singleton] at ha
  unfold tip
  split
  next h =>
    have h' : (g a).2 ≠ v := fun h2 => ha (iff_of_true h h2)
    exact ⟨h',Or.inl (Prod.ext h rfl)⟩
  next h =>
    have h' : (g a).2 = v := by tauto
    exact ⟨h,Or.inr (Prod.ext rfl h')⟩

omit [Fintype V] [DecidableEq V] in
theorem mem_cycle : x ∈ allCycles g ↔ Binary.Flow g x := by
  classical
  simp [allCycles]

end
end RailBridge.Uniform

/-!
# Cuts after `reroute`

The `reroute` operation decreases the cut size by two if the set contains the two other ends and does not contain the vertex.
The operation removes the two edges from the cut at the vertex.
A vertex that has an empty cut keeps an empty cut.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

omit [Fintype V] [DecidableEq E] in
private lemma mem_border_iff_tip {e : E} (he : e ∈ border g {v}) (hv : v ∉ A) :
    e ∈ border g A ↔ tip g v e ∈ A := by
  obtain ⟨_, h | h⟩ := tip_edge he <;> simp [mem_border, h, hv]

omit [Fintype V] in
private lemma card_border_split (h : E → V × V) (hab : a ≠ b) (A : Finset V) :
    (border h A).card =
      (if a ∈ border h A then 1 else 0) + (if b ∈ border h A then 1 else 0) +
        ∑ e ∈ (univ.erase a).erase b, if e ∈ border h A then 1 else 0 := by
  let f : E → ℕ := fun e => if e ∈ border h A then 1 else 0
  have hb' : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  have hsum : (border h A).card = ∑ e : E, f e := by
    rw [← univ_inter (border h A), ← filter_mem_eq_inter, card_filter]
  rw [hsum, ← add_sum_erase univ f (mem_univ a), ← add_sum_erase (univ.erase a) f hb']
  dsimp only [f]
  omega

omit [Fintype V] in
theorem reroute_count (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b) (hv : v ∉ A) :
    (border (reroute g v a b) A).card +
      (if tip g v a ∈ A ∧ tip g v b ∈ A then 2 else 0) = (border g A).card := by
  rw [card_border_split (reroute g v a b) hab A, card_border_split g hab A]
  have hrest :
      ∑ e ∈ (univ.erase a).erase b, (if e ∈ border (reroute g v a b) A then 1 else 0) =
        ∑ e ∈ (univ.erase a).erase b, (if e ∈ border g A then 1 else 0) := by
    refine sum_congr rfl fun e he => ?_
    obtain ⟨heb, hea⟩ := mem_erase.mp he
    have hea' : e ≠ a := (mem_erase.mp hea).1
    simp [mem_border, reroute, hea', heb]
  rw [hrest]
  have ha' : a ∈ border g A ↔ tip g v a ∈ A := mem_border_iff_tip ha hv
  have hb' : b ∈ border g A ↔ tip g v b ∈ A := mem_border_iff_tip hb hv
  have hra : a ∈ border (reroute g v a b) A ↔ ¬ (tip g v a ∈ A ↔ tip g v b ∈ A) := by
    simp [mem_border, reroute]
  have hrb : b ∉ border (reroute g v a b) A := by
    simp [mem_border, reroute, hab.symm]
  by_cases hta : tip g v a ∈ A <;> by_cases htb : tip g v b ∈ A <;>
    simp [ha', hb', hra, hrb, hta, htb, add_comm]

omit [Fintype V] in
theorem reroute_star (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b) :
    border (reroute g v a b) {v} = ((border g {v}).erase a).erase b := by
  have hta : tip g v a ≠ v := (tip_edge ha).1
  have htb : tip g v b ≠ v := (tip_edge hb).1
  ext e
  by_cases hea : e = a
  · subst hea
    simp [mem_border, reroute, hta, htb]
  · by_cases heb : e = b
    · subst heb
      simp [mem_border, reroute, hab.symm]
    · simp [mem_border, reroute, hea, heb]

omit [Fintype V] in
theorem reroute_isolated {u : V} (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b)
    (hu : border g {u} = ∅) : border (reroute g v a b) {u} = ∅ := by
  have hv : v ∉ ({u} : Finset V) := by
    intro hvu
    rw [mem_singleton.mp hvu, hu] at ha
    simp at ha
  have h := reroute_count ha hb hab hv
  rw [hu, card_empty] at h
  exact card_eq_zero.mp (by omega)

end
end RailBridge.Uniform

/-!
# Marks after `reroute`

The set `insert a D` has no edge in `border (reroute g v a b) {v}`.
Each edge in `insert a D` has a first end that is not `v`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

omit [Fintype V] in
theorem reroute_mark (ha : a ∈ border g {v}) (hb : b ∈ border g {v})
    (hd : Disjoint D (border g {v})) (hn : ∀ e ∈ D, (g e).1 ≠ v) :
    Disjoint (insert a D) (border (reroute g v a b) {v}) ∧
    ∀ e ∈ insert a D, (reroute g v a b e).1 ≠ v := by
  have hta : tip g v a ≠ v := (tip_edge ha).1
  have htb : tip g v b ≠ v := (tip_edge hb).1
  have heq : ∀ e ∈ D, reroute g v a b e = g e := fun e he => by
    have hnot : e ∉ border g {v} := disjoint_left.mp hd he
    have hea : e ≠ a := fun h => hnot (h ▸ ha)
    have heb : e ≠ b := fun h => hnot (h ▸ hb)
    simp [reroute, hea, heb]
  refine ⟨disjoint_left.mpr fun e he => ?_, fun e he => ?_⟩
  · rcases mem_insert.mp he with rfl | heD
    · simp [reroute, hta, htb]
    · rw [mem_border, heq e heD, ← mem_border]
      exact disjoint_left.mp hd heD
  · rcases mem_insert.mp he with rfl | heD
    · simpa [reroute] using hta
    · rw [heq e heD]
      exact hn e heD

end
end RailBridge.Uniform

/-!
# Cut submodularity and posimodularity

The number of cut edges is the sum of edge indicators on all edges.
Each edge satisfies the inequality for `A ∪ B` and `A ∩ B`, and for `A \ B` and `B \ A`.
An edge between an external vertex and a vertex in `A ∩ B` gives a smaller sum on `A \ B` and `B \ A`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

omit [Fintype V] [Fintype E] [DecidableEq E] in
private def cutInd (g : E → V × V) (U : Finset V) (e : E) : ℕ :=
  if ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) then 1 else 0

omit [Fintype V] [DecidableEq E] in
private lemma card_border_eq_sum (g : E → V × V) (U : Finset V) :
    (border g U).card = ∑ e : E, cutInd g U e := by
  simp [border, cutInd, card_filter]

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma cutInd_submod (g : E → V × V) (A B : Finset V) (e : E) :
    cutInd g (A ∪ B) e + cutInd g (A ∩ B) e ≤ cutInd g A e + cutInd g B e := by
  by_cases h1 : (g e).1 ∈ A <;> by_cases h2 : (g e).1 ∈ B <;>
    by_cases h3 : (g e).2 ∈ A <;> by_cases h4 : (g e).2 ∈ B <;>
    simp [cutInd, h1, h2, h3, h4]

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma cutInd_posi_le (g : E → V × V) (A B : Finset V) (e : E) :
    cutInd g (A \ B) e + cutInd g (B \ A) e ≤ cutInd g A e + cutInd g B e := by
  by_cases h1 : (g e).1 ∈ A <;> by_cases h2 : (g e).1 ∈ B <;>
    by_cases h3 : (g e).2 ∈ A <;> by_cases h4 : (g e).2 ∈ B <;>
    simp [cutInd, h1, h2, h3, h4]

omit [Fintype V] [DecidableEq E] in
theorem border_submod (g : E → V × V) (A B : Finset V) :
    (border g (A ∪ B)).card + (border g (A ∩ B)).card ≤
      (border g A).card + (border g B).card := by
  simp only [card_border_eq_sum, ← sum_add_distrib]
  exact sum_le_sum fun e _ => cutInd_submod g A B e

omit [Fintype V] [DecidableEq E] in
theorem border_posi {B : Finset V} (ha : a ∈ border g {v}) (hv : v ∉ A)
    (hw : v ∉ B) (hp : tip g v a ∈ A) (hq : tip g v a ∈ B) :
    (border g (A \ B)).card + (border g (B \ A)).card <
      (border g A).card + (border g B).card := by
  simp only [card_border_eq_sum, ← sum_add_distrib]
  refine sum_lt_sum (fun e _ => cutInd_posi_le g A B e) ⟨a, mem_univ a, ?_⟩
  rcases (tip_edge ha).2 with hga | hga <;>
    simp [cutInd, hga, hv, hw, hp, hq]

end
end RailBridge.Uniform
