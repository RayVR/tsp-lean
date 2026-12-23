import JoinRank

/-!
# Signed exchanges between two spanning trees

The cut of a tree edge gives a sign to each edge that can replace it.
The product of the two signs is symmetric in a valid exchange.
-/

namespace RailBridge.DoubleTree
open Finset
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : E → V × V} {T U : Finset E} {i j : E}

/-- A spanning tree on the full vertex set. -/
def Tree (g : E → V × V) (T : Finset E) : Prop :=
  Connected g T ∧ T.card = Fintype.card V - 1

/-- The sign of an edge that crosses a cut. -/
def sign (g : E → V × V) (f : V → Bool) (e : E) : ℤ :=
  ((f (g e).1).toNat : ℤ) - (f (g e).2).toNat

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem sign_zero {f : V → Bool} : sign g f i = 0 ↔ f (g i).1 = f (g i).2 := by
  unfold sign
  cases f (g i).1 <;> cases f (g i).2 <;> decide

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem sign_cases (g : E → V × V) (f : V → Bool) (i : E) :
    sign g f i = -1 ∨ sign g f i = 0 ∨ sign g f i = 1 := by
  unfold sign
  cases f (g i).1 <;> cases f (g i).2 <;> decide

omit [DecidableEq E] in
theorem rank_le (h : Connected g T) : Fintype.card V - 1 ≤ T.card := by
  have hh := connected_rank (S := ∅) (F := T) (ends := g) (by simpa using h) id (by simp)
  simpa using hh

private theorem cut_exists (hT : Tree g T) (hi : i ∈ T) :
    ∃ f : V → Bool, ∀ e ∈ T, sign g f e = if i = e then 1 else 0 := by
  have hn : ¬ Connected g (T.erase i) := by
    intro hc
    have hk := rank_le hc
    exact (not_le.mpr (card_erase_lt_of_mem hi)) (hT.2.trans_le hk)
  unfold Connected at hn
  push_neg at hn
  obtain ⟨b,hb,u,v,huv⟩ := hn
  have h : b (g i).1 ≠ b (g i).2 := by
    intro h
    apply huv
    apply hT.1 b _ u v
    intro e he
    by_cases hi' : e = i
    · exact hi'.symm ▸ h
    exact hb _ (mem_erase.mpr ⟨hi',he⟩)
  let f (v) := decide (b v = b (g i).1)
  refine ⟨f,fun e he => ?_⟩
  by_cases hi' : i = e
  · subst e
    simp [sign,f,h.symm]
  rw [if_neg hi',sign_zero]
  simp [f,hb _ (mem_erase.mpr ⟨Ne.symm hi',he⟩)]

/-- Fundamental cut of an edge, oriented so that its own sign is one. -/
def side (g : E → V × V) (T : Finset E) (i : E) : V → Bool :=
  if h : ∃ f : V → Bool, ∀ e ∈ T, sign g f e = if i = e then 1 else 0 then
    h.choose else fun _ => false

theorem on_tree (hT : Tree g T) (hi : i ∈ T) (hj : j ∈ T) :
    sign g (side g T i) j = if i = j then 1 else 0 := by
  rw [side,dif_pos (cut_exists hT hi)]
  exact (cut_exists hT hi).choose_spec _ hj

/-- The fundamental cuts of the tree expand each signed cut, including signs off the tree. -/
theorem expand (hT : Tree g T) (f : V → Bool) (j : E) :
    ∑ i ∈ T, sign g f i * sign g (side g T i) j = sign g f j := by
  let p (v : V) := (∑ i ∈ T, sign g f i * ((side g T i v).toNat : ℤ)) - (f v).toNat
  have he (e : E) : p (g e).1 - p (g e).2 =
      (∑ i ∈ T, sign g f i * sign g (side g T i) e) - sign g f e := by
    simp only [p,sign,mul_sub,sum_sub_distrib]
    ring
  have hp (e) (he' : e ∈ T) : p (g e).1 = p (g e).2 := by
    rw [← sub_eq_zero,he,sub_eq_zero]
    calc
      _ = ∑ i ∈ T, sign g f i * (if i = e then 1 else 0) :=
        sum_congr rfl fun i hi => by rw [on_tree hT hi he']
      _ = _ := by
        rw [sum_eq_single_of_mem e he']
        · simp
        · intro i _ hi; simp [hi]
  let b (v) := decide (p v = p (g j).1)
  have h := hT.1 b (fun e he => by simp [b,hp e he]) (g j).2 (g j).1
  have hc : p (g j).2 = p (g j).1 := by simpa [b] using h
  exact sub_eq_zero.mp ((he j).symm.trans (sub_eq_zero.mpr hc.symm))

#print axioms expand


omit [Fintype V] [DecidableEq V] in
def changeEdge (T : Finset E) (i j : E) : Finset E := insert j (T.erase i)

private theorem edge_formula (hT : Tree g T) (hi : i ∈ T) (f : V → Bool)
    (hf : ∀ k ∈ T.erase i, f (g k).1 = f (g k).2) (j : E) :
    sign g f i * sign g (side g T i) j = sign g f j := by
  rw [← expand hT f j,sum_eq_single_of_mem i hi]
  intro k hk hki
  rw [sign_zero.mpr (hf k (mem_erase.mpr ⟨hki,hk⟩)),zero_mul]

theorem change_tree (hT : Tree g T) (hi : i ∈ T) (hj : j ∉ T)
    (hs : sign g (side g T i) j ≠ 0) : Tree g (changeEdge T i j) := by
  refine ⟨?_,?_⟩
  · intro f hf
    have h (k) (hk : k ∈ T.erase i) := hf k (mem_insert_of_mem hk)
    have hzero : sign g f i = 0 :=
      (mul_eq_zero.mp ((edge_formula hT hi f h j).trans
        (sign_zero.mpr (hf j (mem_insert_self ..))))).resolve_right hs
    apply hT.1 f
    intro k hk
    by_cases he : k = i
    · subst k; exact sign_zero.mp hzero
    exact h _ (mem_erase.mpr ⟨he,hk⟩)
  · rw [changeEdge,card_insert_of_not_mem (fun h => hj (mem_erase.mp h).2),
      card_erase_add_one hi,hT.2]

theorem reverse_sign (hT : Tree g T) (hi : i ∈ T) (hj : j ∉ T)
    (hs : Tree g (changeEdge T i j)) :
    sign g (side g (changeEdge T i j) j) i = sign g (side g T i) j := by
  let f := side g (changeEdge T i j) j
  have hj' : j ∈ changeEdge T i j := mem_insert_self ..
  have ht (k) (hk : k ∈ T.erase i) : f (g k).1 = f (g k).2 := by
    apply sign_zero.mp
    have hne : j ≠ k := by rintro rfl; exact hj (mem_erase.mp hk).2
    exact (on_tree hs hj' (mem_insert_of_mem hk)).trans (if_neg hne)
  have h := edge_formula hT hi f ht j
  rw [show sign g f j = 1 from (on_tree hs hj' hj').trans (if_pos rfl)] at h
  change sign g f i = _
  rcases sign_cases g (side g T i) j with h'|h'|h' <;> rw [h'] at h ⊢ <;> linarith

/-- The exchange weight vanishes if one tree cannot exchange the two edges. -/
def weight (g : E → V × V) (T U : Finset E) (i j : E) : ℤ :=
  sign g (side g T i) j * sign g (side g U j) i

theorem reverse_weight (hT : Tree g T) (hU : Tree g U) (hi : i ∈ T) (hi' : i ∉ U)
    (hj : j ∈ U) (hj' : j ∉ T) (hw : weight g T U i j ≠ 0) :
    Tree g (changeEdge T i j) ∧ Tree g (changeEdge U j i) ∧
      weight g (changeEdge T i j) (changeEdge U j i) j i = weight g T U i j := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hw
  have h₁ := change_tree hT hi hj' ha
  have h₂ := change_tree hU hj hi' hb
  exact ⟨h₁,h₂,congrArg₂ (· * ·) (reverse_sign hT hi hj' h₁) (reverse_sign hU hj hi' h₂)⟩

theorem row_sum (hT : Tree g T) (hU : Tree g U) (hi : i ∈ T) :
    ∑ j ∈ U, weight g T U i j = 1 := by
  exact (expand hU (side g T i) i).trans ((on_tree hT hi hi).trans (if_pos rfl))

theorem col_sum (hT : Tree g T) (hU : Tree g U) (hj : j ∈ U) :
    ∑ i ∈ T, weight g T U i j = 1 := by
  simp only [weight,mul_comm (sign g (side g T _) j)]
  exact row_sum hU hT hj

#print axioms reverse_weight
#print axioms row_sum

end
end RailBridge.DoubleTree
