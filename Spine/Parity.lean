import TripleParityJoin
import PrefixAssignment

/-!
# Two parity corrections on ordered blocks
-/

namespace Spine
open Finset RailBridge TightChain
noncomputable section

abbrev Contact (I : Type) := (I × Bool) × (I × Bool)

variable {I : Type} [Fintype I] [LinearOrder I]

def hit (v w : I × Bool) : ZMod 2 := if v = w then 1 else 0

def ends (e : Contact I) (f : I × Bool → ZMod 2) := f e.1 + f e.2

def total {E : Type} (g : E → Contact I) (s : Finset E) (f : I × Bool → ZMod 2) :=
  ∑ j ∈ s, ends (g j) f

omit [Fintype I] in
lemma hit_head (e : Contact I) (p : I × Bool)
    (hp : p.1 < e.2.1) : ends e (hit p) = hit p e.1 := by
  have h : p ≠ e.2 := fun eq => hp.ne (congrArg Prod.fst eq)
  simp [ends, hit, h]

omit [Fintype I] in
/-- Each requested port has a forward edge. Its other end has a larger block index.
Process the requests in order to give each port the specified parity. -/
theorem correct_ports {E : Type} [DecidableEq E] (P : E → Contact I)
    (A₀ : Finset E) (z : I × Bool → ZMod 2) (S : Finset (I × Bool))
    (hp : ∀ j, (P j).1.1 < (P j).2.1)
    (hs : ∀ p ∈ S, ∃ j ∈ A₀, (P j).1 = p) :
    ∃ F : Finset E, F ⊆ A₀ ∧ ∀ p ∈ S, total P F (hit p) = z p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨∅,by simp,by simp [h]⟩
    obtain ⟨v,hv,hmax⟩ := exists_max_image S Prod.fst h
    obtain ⟨j,hjk,hj⟩ := hs _ hv
    obtain ⟨A,hk,hA⟩ := ih (S.erase v) (erase_ssubset hv)
      (fun p h => hs p (mem_of_mem_erase h))
    have ht (p) (h : p ∈ S) : ends (P j) (hit p) = hit p v := by
      have hlt := hp j
      rw [hj] at hlt
      rw [hit_head _ _ ((hmax p h).trans_lt hlt),hj]
    let F := if j ∈ A then A.erase j else insert j A
    have hF (p) (h : p ∈ S) : total P F (hit p) = total P A (hit p) + hit p v := by
      unfold total F
      by_cases hh : j ∈ A
      · rw [if_pos hh, ← add_sum_erase A _ hh, ht p h]
        have hz : ∀ z : ZMod 2, z + z = 0 := by decide
        rw [add_right_comm, hz,zero_add]
      · rw [if_neg hh,sum_insert hh,ht p h,add_comm]
    by_cases hm : total P A (hit v) = z v
    · exact ⟨A,hk,fun p h => if he : p = v then he.symm ▸ hm else hA p (mem_erase.mpr ⟨he,h⟩)⟩
    refine ⟨F,?_,?_⟩
    · unfold F
      split
      · exact (erase_subset _ _).trans hk
      · exact insert_subset hjk hk
    intro p h
    rw [hF p h]
    by_cases hvp : p = v
    · subst p
      have hz : ∀ x y : ZMod 2, x ≠ y → x + 1 = y := by decide
      simpa [hit] using hz _ _ hm
    · simp [hA _ (mem_erase.mpr ⟨hvp,h⟩),hit,hvp]

variable [OrderTop I]

/-- One forward edge for each block before the last implies connectivity. -/
theorem forward (f : I → Bool) (h : ∀ i, i ≠ ⊤ → ∃ j, i < j ∧ f i = f j) :
    ∀ i j, f i = f j := by
  suffices ∀ i, f i = f ⊤ from fun i j => (this i).trans (this j).symm
  intro i
  by_contra hi
  let s := univ.filter fun j => f j ≠ f ⊤
  have hn : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hm := (mem_filter.mp (max'_mem s hn)).2
  obtain ⟨j,hj,hf⟩ := h _ (fun he => hm (congrArg f he))
  exact not_le_of_gt hj (le_max' s j (mem_filter.mpr ⟨mem_univ _,hf ▸ hm⟩))

def onBlocks (f : I → ZMod 2) (p : I × Bool) := f p.1

omit [LinearOrder I] [Fintype I] [OrderTop I] in
lemma total_add (P : I → Contact I) (F : Finset I) (f g : I × Bool → ZMod 2) :
    total P F (f+g) = total P F f + total P F g := by
  unfold total
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [ends,Pi.add_apply]; abel

/-- Use edges of the first assignment to correct the parity of the selected edges. -/
theorem correct_blocks (Q P : I → Contact I) (F : Finset I)
    (hq : ∀ j, (Q j).1.1 < (Q j).2.1)
    (hfrom : ∀ i, i ≠ ⊤ → ∃ j, (Q j).1.1 = i) :
    ∃ J, ∀ f : I → ZMod 2, total Q J (onBlocks f) = total P F (onBlocks f) := by
  refine subset_parity_exists (fun j => ((Q j).1.1,(Q j).2.1)) ?_
    (fun f => total P F (onBlocks f)) (fun f g => total_add P F (onBlocks f) (onBlocks g)) ?_
  · intro f hf
    refine forward f ?_
    intro i hi
    obtain ⟨j,rfl⟩ := hfrom i hi
    exact ⟨_,hq j,hf j⟩
  · have hz : (1:ZMod 2)+1=0 := by decide
    simp [total,ends,onBlocks,hz]

omit [OrderTop I] [Fintype I] in
lemma hit_split (v : I) :
    hit (v,false) + hit (v,true) = onBlocks (fun i => if v = i then 1 else 0) := by
  funext w
  cases h : w.2 <;> simp [onBlocks,hit,Prod.ext_iff,h]

variable [OrderBot I]

/-- One edge in each direction at an interior block.
The first block has two sources, and the last block has two targets. -/
theorem assignment_even (Q : I → Contact I) (σ : Equiv.Perm I)
    (hs : ∀ j, (Q j).1.1 = src j) (ht : ∀ j, (Q j).2.1 = dst (σ j)) (f : I → ZMod 2) :
    total Q univ (onBlocks f) = 0 := by
  have h (a b : I) : (∑ i, f (if i = a then b else i)) = f b - f a + ∑ i, f i := by
    rw [← add_sum_erase _ (fun i => f (if i = a then b else i)) (mem_univ a),
      ← add_sum_erase _ f (mem_univ a), if_pos rfl]
    have hr : ∑ i ∈ univ.erase a, f (if i = a then b else i) = ∑ i ∈ univ.erase a, f i :=
      sum_congr rfl (fun _ hi => by rw [if_neg (mem_erase.mp hi).1])
    rw [hr]
    abel
  have hh : (∑ i, f (dst (σ i))) = ∑ i, f (dst i) := Equiv.sum_comp σ (fun i => f (dst i))
  simp only [total,ends,onBlocks,hs,ht,sum_add_distrib,hh]
  unfold src dst
  rw [h,h]
  have hz : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [add_add_add_comm, sub_add_sub_cancel, sub_self, hz, zero_add]

end
end Spine

/-!
# A port for the parity correction
-/

namespace Spine
open Finset RailBridge TightChain
noncomputable section

variable {I : Type} [Fintype I] [LinearOrder I] [OrderBot I] [OrderTop I] [Nontrivial I]
    {Q P : I → Contact I}

omit [OrderTop I] [OrderBot I] [Nontrivial I] in
private theorem source_test (v : I × Bool) (a : I)
    (ha : ∀ j, j ≠ a → (Q j).1 ≠ v)
    (hb : ∀ j, (Q j).2 ≠ v) :
    total Q univ (hit v) = 1 ∨ ∀ j, ends (Q j) (hit v) = 0 := by
  have h (j) (hj : j ≠ a) : ends (Q j) (hit v) = 0 := by
    simp [ends,hit,Ne.symm (ha _ hj),Ne.symm (hb _)]
  by_cases he : (Q a).1 = v
  · left
    unfold total
    rw [sum_eq_single_of_mem a (mem_univ _) (fun j _ hj => h j hj)]
    simp [ends,hit,he,Ne.symm (hb _)]
  right
  intro j
  rcases eq_or_ne j a with rfl|hne
  · simp [ends,hit,Ne.symm he,Ne.symm (hb _)]
  · exact h j hne

omit [Fintype I] [Nontrivial I] in
private theorem source_unique {j i : I} (h : src j = i) (hi : i ≠ ⊥) : j = i := by
  by_cases h' : j = ⊤
  · exact False.elim (hi (h.symm.trans (by simp [src,dst,h'])))
  · exact (src_of_ne_top h').symm.trans h

omit [Fintype I] [Nontrivial I] in
private theorem target_unique {j i : I} (h : dst j = i) (hi : i ≠ ⊤) : j = i := by
  by_cases h' : j = ⊥
  · exact False.elim (hi (h.symm.trans (by simp [src,dst,h'])))
  · exact (dst_of_ne_bot h').symm.trans h

/-- Keep one of the first two positions in reserve.
At each block one port has odd use in the first row or has a spare edge of the second list. -/
theorem spare_position (σ : Equiv.Perm I)
    (hs : ∀ j, (Q j).1.1 = src j) (ht : ∀ j, (Q j).2.1 = dst (σ j))
    (hu : ∀ j, (P j).1.1 = src j)
    (hl : ∀ j, dst (σ j) = ⊤ → (Q j).2.2 = decide (σ j = ⊤))
    (hf : ∀ j, src j = ⊥ → (P j).1.2 = decide (j = ⊤))
    (hc : ∀ i, i ≠ ⊥ → i ≠ ⊤ → (P i).1.2 = !(Q (σ.symm i)).2.2) :
    ∃ k, (∀ i, i ≠ ⊤ → ∃ j, j ≠ k ∧ src j = i) ∧
      ∀ i, ∃ b, total Q univ (hit (i,b)) = 1 ∨
        (∀ j, ends (Q j) (hit (i,b)) = 0) ∧ ∃ j, j ≠ k ∧ (P j).1 = (i,b) := by
  letI : BoundedOrder I := {}
  have hne : (⊥ : I) ≠ ⊤ := bot_ne_top
  let k : I := if (Q ⊥).1.2 then ⊤ else ⊥
  let z : I := if (Q ⊥).1.2 then ⊥ else ⊤
  have hz : src z = ⊥ := by unfold z; split <;> simp [src,hne]
  have hzk : z ≠ k := by unfold z k; split <;> simp [hne,Ne.symm hne]
  have hin (i : I) (h : i ≠ ⊥) (h' : i ≠ ⊤) : i ≠ k := by unfold k; split <;> assumption
  refine ⟨k,?_,?_⟩
  · intro i hi
    rcases eq_or_ne i ⊥ with rfl|hn
    · exact ⟨z,hzk,hz⟩
    exact ⟨i,hin _ hn hi,src_of_ne_top hi⟩
  intro i
  by_cases hi : i = ⊤
  · subst i
    let a := σ.symm ⊤
    have he : σ a = ⊤ := σ.apply_symm_apply _
    have ha (j) : (Q j).1.1 ≠ ⊤ := (hs _).trans_ne (src_ne_top _)
    have hb : (Q a).2 = (⊤,true) := by
      have h : dst (σ a) = ⊤ := by rw [he,dst_top]
      exact Prod.ext ((ht a).trans h) (by simp [hl a h,he])
    have hneq (j) (hj : j ≠ a) : (Q j).2 ≠ (⊤,true) := by
      intro eq
      have h : dst (σ j) = ⊤ := (ht j).symm.trans (congrArg Prod.fst eq)
      have heq : σ j = ⊤ := of_decide_eq_true ((hl j h).symm.trans (congrArg Prod.snd eq))
      exact hj (σ.injective (heq.trans he.symm))
    refine ⟨true,Or.inl ?_⟩
    unfold total
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [ends,hit,hb,show ((⊤ : I),true) ≠ (Q a).1 from
        fun eq => ha a (congrArg Prod.fst eq.symm)]
    · intro j _ hj
      simp [ends,hit,Ne.symm (hneq j hj),show ((⊤ : I),true) ≠ (Q j).1 from
        fun eq => ha j (congrArg Prod.fst eq.symm)]
  by_cases hi' : i = ⊥
  · subst i
    let b := (P z).1.2
    have he : b ≠ (Q ⊥).1.2 := by
      unfold b
      rw [hf _ hz]
      cases h : (Q ⊥).1.2 <;> simp [z,h,hne]
    refine ⟨b,(source_test (⊥,b) ⊤ ?_ ?_).imp_right fun h =>
      ⟨h,z,hzk,Prod.ext ((hu _).trans hz) rfl⟩⟩
    · intro j hj eq
      have heq : j = ⊥ := (src_of_ne_top hj).symm.trans ((hs _).symm.trans (congrArg Prod.fst eq))
      subst j
      have ee := congrArg Prod.snd eq.symm
      exact he ee
    · intro j eq
      exact dst_ne_bot _ ((ht _).symm.trans (congrArg Prod.fst eq))
  let b := (P i).1.2
  refine ⟨b,(source_test (i,b) i ?_ ?_).imp_right fun h =>
    ⟨h,i,hin _ hi' hi,Prod.ext ((hu _).trans (src_of_ne_top hi)) rfl⟩⟩
  · intro j hj eq
    exact hj (source_unique ((hs _).symm.trans (congrArg Prod.fst eq)) hi')
  · intro j eq
    have he : σ j = i := target_unique ((ht _).symm.trans (congrArg Prod.fst eq)) hi
    have h := hc i hi' hi
    have hsnd := congrArg Prod.snd eq
    change (Q j).2.2 = (P i).1.2 at hsnd
    rw [← σ.eq_symm_apply.mpr he,hsnd] at h
    cases hv : (P i).1.2 <;> simp [hv] at h

end
end Spine
