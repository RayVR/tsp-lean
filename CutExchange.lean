import TreeSigns
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cut signs of a pair of spanning trees

An exchange from a single cut edge to two cut edges has total signed weight two
if the cut has four edges. The reverse sum is at most two.
-/

namespace RailBridge.DoubleTree
open Finset
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : E → V × V} {T U : Finset E} {i j : E}

variable {C : Finset E} {f : V → Bool}

/-- A cut records exactly the nonzero entries of its signed vector. -/
def Cut (g : E → V × V) (f : V → Bool) (C : Finset E) : Prop :=
  ∀ i, i ∈ C ↔ sign g f i ≠ 0

private theorem cut_expand (hC : Cut g f C) (hT : Tree g T) (j : E) :
    ∑ i ∈ T ∩ C, sign g f i * sign g (side g T i) j = sign g f j := by
  refine (sum_subset (inter_subset_left) ?_).trans (expand hT f j)
  intro i hi hn
  have hz : sign g f i = 0 := by_contra fun h => hn (mem_inter.mpr ⟨hi,(hC i).mpr h⟩)
  rw [hz,zero_mul]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem unit_sign (hC : Cut g f C) (hi : i ∈ C) :
    sign g f i = -1 ∨ sign g f i = 1 := by
  exact (sign_cases g f i).imp_right (fun h => h.resolve_left ((hC i).mp hi))

private theorem one_inside (hC : Cut g f C) (hT : Tree g T) (hU : Tree g U)
    (ht : (T ∩ C).card = 1) :
    ∑ i ∈ T ∩ C, ∑ j ∈ U ∩ C, weight g T U i j = 1 := by
  obtain ⟨i,hi⟩ := card_eq_one.mp ht
  have hi' : i ∈ C := (mem_inter.mp (hi.symm ▸ mem_singleton_self i : i ∈ T ∩ C)).2
  have hs : sign g f i * sign g f i = 1 := by
    rcases unit_sign hC hi' with h|h <;> rw [h] <;> norm_num
  have ha (j) : sign g (side g T i) j = sign g f i * sign g f j := by
    have h := cut_expand hC hT j
    rw [hi,sum_singleton] at h
    rw [← h,← mul_assoc,hs,one_mul]
  rw [hi,sum_singleton]
  simp only [weight,ha,mul_assoc,← mul_sum]
  rw [cut_expand hC hU,hs]

/-- With two tree edges on the cut, a path between its two sides
uses exactly one of these two edges, in the direction of the path. -/
private theorem aligned (hC : Cut g f C) (hT : Tree g T) (ht : (T ∩ C).card = 2)
    (hi : i ∈ T ∩ C) (hj : j ∈ C) :
    0 ≤ sign g f j * (sign g f i * sign g (side g T i) j) := by
  have hc := card_erase_add_one hi
  rw [ht] at hc
  obtain ⟨k,hk⟩ := card_eq_one.mp (show ((T ∩ C).erase i).card = 1 by omega)
  have hk' : k ∈ (T ∩ C).erase i := by rw [hk]; simp
  have hh := cut_expand hC hT j
  rw [← add_sum_erase _ _ hi,hk,sum_singleton] at hh
  have hb : -1 ≤ sign g f k * sign g (side g T k) j ∧
      sign g f k * sign g (side g T k) j ≤ 1 := by
    have hv := unit_sign hC (mem_inter.mp (mem_erase.mp hk').2).2
    rcases hv with h|h <;> rcases sign_cases g (side g T k) j with a|a|a <;>
      rw [h,a] <;> norm_num
  rcases unit_sign hC hj with h|h <;> rw [h] at hh ⊢ <;> linarith

theorem two_inside (hC : Cut g f C) (hT : Tree g T) (hU : Tree g U)
    (ht : (T ∩ C).card = 2) (hu : (U ∩ C).card = 2) :
    0 ≤ ∑ i ∈ T ∩ C, ∑ j ∈ U ∩ C, weight g T U i j := by
  refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
  have he := mul_nonneg (aligned hC hT ht hi (mem_inter.mp hj).2)
    (aligned hC hU hu hj (mem_inter.mp hi).2)
  unfold weight
  rcases unit_sign hC (mem_inter.mp hi).2 with a|a <;>
    rcases unit_sign hC (mem_inter.mp hj).2 with b|b <;> rw [a,b] at he <;> simpa using he

theorem outgoing (hC : Cut g f C) (hT : Tree g T) (hU : Tree g U)
    (ht : (T ∩ C).card = 1) (hu : (U ∩ C).card = 3) :
    ∑ i ∈ T \ C, ∑ j ∈ U ∩ C, weight g T U i j = 2 := by
  rw [← sdiff_inter_self_left T C,sum_sdiff_eq_sub inter_subset_left,
    one_inside hC hT hU ht,sum_comm]
  rw [sum_congr rfl (fun j hj => col_sum hT hU (mem_inter.mp hj).1),sum_const,hu]
  norm_num

theorem incoming (hC : Cut g f C) (hT : Tree g T) (hU : Tree g U)
    (ht : (T ∩ C).card = 2) (hu : (U ∩ C).card = 2) :
    ∑ i ∈ T ∩ C, ∑ j ∈ U \ C, weight g T U i j ≤ 2 := by
  rw [sum_comm,← sdiff_inter_self_left U C,sum_sdiff_eq_sub inter_subset_left,
    sum_comm,sum_comm (s := U ∩ C)]
  rw [sum_congr rfl (fun i hi => row_sum hT hU (mem_inter.mp hi).1),sum_const,ht]
  norm_num
  linarith [two_inside hC hT hU ht hu]

#print axioms outgoing
#print axioms incoming


variable [Fintype E]

/-- Each choice of the first tree determines the second tree. -/
def pairs (g : E → V × V) : Finset (Finset E) :=
  univ.filter fun T => Tree g T ∧ Tree g Tᶜ

omit [DecidableEq V] in
theorem mem_pairs : T ∈ pairs g ↔ Tree g T ∧ Tree g Tᶜ := by
  simp [pairs]

omit [Fintype E] in
private theorem reverse_set (hi : i ∈ T) (hj : j ∉ T) :
    changeEdge (changeEdge T i j) j i = T := by
  ext k
  by_cases h : k = i
  · simp [changeEdge,h,hi]
  by_cases h' : k = j <;> simp [changeEdge,h,h',hj]
  exact h' ▸ h

private theorem other_tree (hi : i ∈ T) (hj : j ∉ T) :
    (changeEdge T i j)ᶜ = changeEdge Tᶜ j i := by
  ext k
  by_cases h : k = i
  · have hne : i ≠ j := by intro h; exact hj (h ▸ hi)
    simp [changeEdge,h,hne]
  by_cases h' : k = j <;> simp [changeEdge,h,h',hj]
  exact h' ▸ h

private theorem exchange (hT : T ∈ pairs g) (hi : i ∈ T) (hj : j ∈ Tᶜ)
    (hw : weight g T Tᶜ i j ≠ 0) :
    changeEdge T i j ∈ pairs g ∧ j ∈ changeEdge T i j ∧ i ∈ (changeEdge T i j)ᶜ ∧
      weight g (changeEdge T i j) (changeEdge T i j)ᶜ j i = weight g T Tᶜ i j := by
  obtain ⟨h₁,h₂⟩ := mem_pairs.mp hT
  have hj' := mem_compl.mp hj
  obtain ⟨ht,hu,he⟩ := reverse_weight h₁ h₂ hi (by simpa using hi) hj hj' hw
  rw [mem_pairs,other_tree hi hj']
  exact ⟨⟨ht,hu⟩,mem_insert_self ..,mem_insert_self ..,he⟩

private theorem gain (hi : i ∈ T \ C) (hj : j ∈ Tᶜ ∩ C) :
    (changeEdge T i j ∩ C).card = (T ∩ C).card + 1 := by
  obtain ⟨_,hi'⟩ := mem_sdiff.mp hi
  obtain ⟨hjt,hjc⟩ := mem_inter.mp hj
  have h : changeEdge T i j ∩ C = insert j (T ∩ C) := by
    ext e
    by_cases he : e = i
    · have hij : i ≠ j := fun h => hi' (h ▸ hjc)
      simp [he,hi',hij]
    by_cases he' : e = j <;> simp [changeEdge,he,he',hjc]
  rw [h,card_insert_of_not_mem (fun h => mem_compl.mp hjt (mem_inter.mp h).1)]

private theorem loss (hi : i ∈ T ∩ C) (hj : j ∈ Tᶜ \ C) :
    (T ∩ C).card = (changeEdge T i j ∩ C).card + 1 := by
  have hit := (mem_inter.mp hi).1
  have hjt := mem_compl.mp (mem_sdiff.mp hj).1
  have hji : j ∈ changeEdge T i j \ C :=
    mem_sdiff.mpr ⟨mem_insert_self ..,(mem_sdiff.mp hj).2⟩
  have hij : i ∈ (changeEdge T i j)ᶜ ∩ C := by
    rw [other_tree hit hjt]
    exact mem_inter.mpr ⟨mem_insert_self ..,(mem_inter.mp hi).2⟩
  simpa only [reverse_set hit hjt] using gain hji hij


/-- Partitions with a prescribed number of cut edges in the first tree. -/
def group (g : E → V × V) (C : Finset E) (r : ℕ) :=
  (pairs g).filter fun T => (T ∩ C).card = r

private theorem transfer (g : E → V × V) (C : Finset E) :
    (∑ T ∈ group g C 1, ∑ i ∈ T \ C, ∑ j ∈ Tᶜ ∩ C, weight g T Tᶜ i j) =
    (∑ T ∈ group g C 2, ∑ i ∈ T ∩ C, ∑ j ∈ Tᶜ \ C, weight g T Tᶜ i j) := by
  let M := Σ _ : Finset E, E × E
  let A : Finset M := (group g C 1).sigma fun T => (T \ C) ×ˢ (Tᶜ ∩ C)
  let B : Finset M := (group g C 2).sigma fun T => (T ∩ C) ×ˢ (Tᶜ \ C)
  let w : M → ℤ := fun ⟨T,i,j⟩ => weight g T Tᶜ i j
  let sw : M → M := fun ⟨T,i,j⟩ => ⟨changeEdge T i j,j,i⟩
  have forward (x : M) (hx : x ∈ A) (hw : w x ≠ 0) :
      sw x ∈ B ∧ sw (sw x) = x ∧ w (sw x) = w x := by
    rcases x with ⟨T,i,j⟩
    obtain ⟨ht,h⟩ := mem_sigma.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨hT,hk⟩ := mem_filter.mp ht
    obtain ⟨hit,hic⟩ := mem_sdiff.mp hi
    obtain ⟨hjt,hjc⟩ := mem_inter.mp hj
    obtain ⟨hq,h₁,h₂,he⟩ := exchange hT hit hjt hw
    refine ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨hq,(gain hi hj).trans (by rw [hk])⟩,
      mem_product.mpr ⟨mem_inter.mpr ⟨h₁,hjc⟩,mem_sdiff.mpr ⟨h₂,hic⟩⟩⟩,?_,he⟩
    simp only [sw,reverse_set hit (mem_compl.mp hjt)]
  have back (x : M) (hx : x ∈ B) (hw : w x ≠ 0) :
      sw x ∈ A ∧ sw (sw x) = x ∧ w (sw x) = w x := by
    rcases x with ⟨T,i,j⟩
    obtain ⟨ht,h⟩ := mem_sigma.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨hT,hk⟩ := mem_filter.mp ht
    obtain ⟨hit,hic⟩ := mem_inter.mp hi
    obtain ⟨hjt,hjc⟩ := mem_sdiff.mp hj
    obtain ⟨hq,h₁,h₂,he⟩ := exchange hT hit hjt hw
    have heq : (changeEdge T i j ∩ C).card = 1 := by
      exact Nat.succ.inj ((loss hi hj).symm.trans hk)
    refine ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨hq,heq⟩,
      mem_product.mpr ⟨mem_sdiff.mpr ⟨h₁,hjc⟩,mem_inter.mpr ⟨h₂,hic⟩⟩⟩,?_,he⟩
    simp only [sw,reverse_set hit (mem_compl.mp hjt)]
  have hsum : ∑ x ∈ A, w x = ∑ x ∈ B, w x := by
    apply sum_bij_ne_zero (fun x _ _ => sw x)
    · exact fun x hx hw => (forward x hx hw).1
    · intro x hx hw y hy hyw h
      exact (forward x hx hw).2.1.symm.trans ((congrArg sw h).trans (forward y hy hyw).2.1)
    · intro y hy hw
      obtain ⟨h,h',he⟩ := back y hy hw
      exact ⟨sw y,h,he.trans_ne hw,h'⟩
    · exact fun x hx hw => (forward x hx hw).2.2.symm
  unfold A B at hsum
  rw [sum_sigma,sum_sigma] at hsum
  simpa only [w,sum_product] using hsum

theorem counts_add (T C : Finset E) : (T ∩ C).card + (Tᶜ ∩ C).card = C.card := by
  have hh : Tᶜ ∩ C = C \ T := by ext; simp [and_comm]
  rw [hh,inter_comm,add_comm,card_sdiff_add_card_inter]

/-- For a four-edge cut, at least as many partitions use two edges as use one. -/
theorem one_le_two (hC : Cut g f C) (hc : C.card = 4) :
    (group g C 1).card ≤ (group g C 2).card := by
  have ht := transfer g C
  have ho (T) (h : T ∈ group g C 1) :
      ∑ i ∈ T \ C, ∑ j ∈ Tᶜ ∩ C, weight g T Tᶜ i j = 2 := by
    obtain ⟨hT,hk⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_pairs.mp hT
    exact outgoing hC ha hb hk (by have := counts_add T C; omega)
  have hi (T) (h : T ∈ group g C 2) :
      ∑ i ∈ T ∩ C, ∑ j ∈ Tᶜ \ C, weight g T Tᶜ i j ≤ 2 := by
    obtain ⟨hT,hk⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_pairs.mp hT
    exact incoming hC ha hb hk (by have := counts_add T C; omega)
  have h := (sum_congr rfl ho).symm.trans_le (ht.trans_le (sum_le_sum hi))
  simp only [sum_const,nsmul_eq_mul] at h
  omega

#print axioms one_le_two


omit [DecidableEq V] in
theorem compl_mem (h : T ∈ pairs g) : Tᶜ ∈ pairs g := by
  obtain ⟨hT,hU⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨hU,by simpa using hT⟩

omit [DecidableEq V] in
theorem complement_sum (g : E → V × V) (a : Finset E → ℕ) :
    ∑ T ∈ pairs g, a Tᶜ = ∑ T ∈ pairs g, a T := by
  exact sum_nbij' (fun t => tᶜ) (fun t => tᶜ) (fun _ h => compl_mem h)
    (fun _ h => compl_mem h) (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) (by simp)

omit [Fintype E] [DecidableEq V] in
private theorem meets (hC : Cut g f C) (hn : 0 < C.card) (hT : Tree g T) :
    1 ≤ (T ∩ C).card := by
  obtain ⟨i,hi⟩ := card_pos.mp hn
  by_contra h
  have he (e) (he : e ∈ T) : f (g e).1 = f (g e).2 := by
    apply sign_zero.mp
    by_contra hne
    exact h (card_pos.mpr ⟨e,mem_inter.mpr ⟨he,(hC _).mpr hne⟩⟩)
  exact (hC _).mp hi (sign_zero.mpr (hT.1 f he _ _))

/-- The same uniform law gives probability at least one third to a two-two split
of each four-edge cut. The graph can have repeated edges. -/
theorem four_split (hC : Cut g f C) (hc : C.card = 4) :
    (pairs g).card ≤ 3 * (group g C 2).card := by
  have hb : (pairs g).card = 2 * (group g C 1).card + (group g C 2).card := by
    unfold group
    rw [card_filter,card_filter,two_mul]
    conv_rhs =>
      lhs
      rhs
      rw [← complement_sum g (fun T => if (T ∩ C).card = 1 then 1 else 0)]
    rw [← sum_add_distrib,← sum_add_distrib,card_eq_sum_ones (pairs g)]
    refine sum_congr rfl fun T hT => ?_
    have h := counts_add T C
    have ha := meets hC (by omega) (mem_pairs.mp hT).1
    have hb := meets hC (by omega) (mem_pairs.mp hT).2
    split_ifs <;> omega
  have := one_le_two hC hc
  omega

/-- The smallest even integer no less than the tree count. -/
def rounded (n : ℕ) : ℕ := n + n % 2

/-- Simultaneous bounds for the cut counts after separate parity corrections.
This statement does not construct a single correction for all cuts. -/
theorem rounded_mean (hC : Cut g f C) :
    3 * (∑ T ∈ pairs g, rounded (T ∩ C).card) ≤ 2 * max 3 C.card * (pairs g).card := by
  let q (T : Finset E) := if C.card = 4 ∧ (T ∩ C).card = 2 then 6 else 0
  have hb (T : Finset E) (_ : T ∈ pairs g) :
      3 * (rounded (T ∩ C).card + rounded (Tᶜ ∩ C).card) + q T ≤
      4 * max 3 C.card + (if C.card = 4 then 2 else 0) := by
    have := counts_add T C
    unfold q rounded
    split_ifs <;> omega
  have he := sum_le_sum hb
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,
    complement_sum g (fun T => rounded (T ∩ C).card),sum_const,smul_eq_mul] at he
  by_cases hc : C.card = 4
  · have hh : (∑ T ∈ pairs g, q T) = (group g C 2).card * 6 := by
      simp only [q,hc,true_and,← sum_filter,sum_const,smul_eq_mul,group]
    rw [hh] at he
    have hf := four_split hC hc
    norm_num [hc] at he ⊢
    omega
  · simp only [q,hc,false_and,if_false,sum_const_zero,add_zero] at he
    nlinarith

#print axioms four_split
#print axioms rounded_mean

end
end RailBridge.DoubleTree
