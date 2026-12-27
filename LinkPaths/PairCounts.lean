import LinkPaths.ChangePair
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Count separated pairs by their colors

Each separated pair contributes to two ordered counts. If no
separation is possible, every color except the repeated one must
satisfy a lower bound on its share.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E I J : Type} [DecidableEq E] [DecidableEq I]
    {g : E → V × V} {D : Finset E} {p q : E → I} {a b : I}
    {u : J × Bool → E} {K : Finset J} {j : J}
variable [Fintype I]

omit [DecidableEq E] in
private theorem at_most_two (K : Finset J) (u : J × Bool → E) (p : E → I) :
    (∑ b : I, ∑ c ∈ univ.erase b, (between K u p b c).card) ≤ 2 * K.card := by
  let n (b c : I) (i : J) := if p (u (i,false)) = b ∧ p (u (i,true)) = c then 1 else 0
  have ht : ∑ b, ∑ c, ∑ i ∈ K, n b c i = K.card := by
    simp_rw [sum_comm (s := univ) (t := K)]
    simp [n,ite_and]
  calc
    _ ≤ ∑ b, ∑ c ∈ univ.erase b, ∑ i ∈ K, (n b c i + n c b i) := by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro c _
      rw [between,card_filter]
      refine sum_le_sum fun i _ => ?_
      split
      · rename_i h
        obtain ⟨_|_,h₁,h₂⟩ := h <;> simp at h₂ <;> simp [n,h₁,h₂]
      exact Nat.zero_le _
    _ ≤ ∑ b, ∑ c, ∑ i ∈ K, (n b c i + n c b i) :=
      sum_le_sum fun b _ => sum_le_sum_of_subset (erase_subset _ _)
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [ht,sum_comm (f := fun b c => ∑ i ∈ K, n c b i),ht,two_mul]

omit [DecidableEq E] in
theorem count_pairs (hj : j ∈ K) (he : ∀ t, p (u (j,t)) = a) :
    (∑ b : I, ∑ c ∈ univ.erase b, (between K u p b c).card) + 2 ≤ 2 * K.card := by
  classical
  have eq (b c : I) (hn : c ≠ b) :
      between K u p b c = between (K.erase j) u p b c := by
    ext i
    rw [mem_between,mem_between,mem_erase]
    by_cases h : i = j
    · subst i
      by_cases h₁ : a = b <;> simp [he,h₁,hn.symm]
    simp [h]
  have hc : (∑ b : I, ∑ c ∈ univ.erase b, (between K u p b c).card) ≤ 2 * (K.erase j).card := by
    refine le_trans (le_of_eq ?_) (at_most_two (K.erase j) u p)
    exact sum_congr rfl fun b _ => sum_congr rfl fun c hc =>
      congrArg card (eq b c (mem_erase.mp hc).1)
  have := card_erase_add_one hj
  omega

#print axioms count_pairs

variable [Fintype E]

omit [Fintype I] in
private theorem forced
    (hu : Function.Injective u) (hp : ∀ i, Connected g (D.filter fun e => p e = i))
    (he : ∀ t, p (u (j,t)) = a)
    (hs : ∀ i ∈ K, i ≠ j → p (u (i,false)) ≠ p (u (i,true)))
    (hn : ∀ q : E → I, (∀ i, Connected g (D.filter fun e => q e = i)) →
      ∃ i ∈ K, q (u (i,false)) = q (u (i,true))) (hab : a ≠ b) :
    1 ≤ (between K u p a b).card := by
  obtain ⟨q,hq,h,_⟩ := change_pair hu hp he hs hab
  obtain ⟨i,hi,hi'⟩ := hn q hq
  exact card_pos.mpr ⟨i,(h i hi hi').1⟩

/-- If a single pair has colors a and b, transfer the equality to
color b. Every other color must then occur with b. -/
private theorem charge
    (hu : Function.Injective u) (hp : ∀ i, Connected g (D.filter fun e => p e = i))
    (he : ∀ t, p (u (j,t)) = a)
    (hs : ∀ i ∈ K, i ≠ j → p (u (i,false)) ≠ p (u (i,true)))
    (hn : ∀ q : E → I, (∀ i, Connected g (D.filter fun e => q e = i)) →
      ∃ i ∈ K, q (u (i,false)) = q (u (i,true))) (hab : a ≠ b) :
    min (Fintype.card I) 4 ≤ (between K u p a b).card +
      ∑ c ∈ univ.erase b, (between K u p b c).card := by
  let A := between K u p a b
  have ha := forced hu hp he hs hn hab
  by_cases hm : 1 < A.card
  · have heq : A = between K u p b a := by
      ext i
      simp only [A,mem_between,Bool.exists_bool,Bool.not_false,Bool.not_true]
      tauto
    have hb := single_le_sum (s := univ.erase b) (f := fun c => (between K u p b c).card)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hab,mem_univ _⟩)
    dsimp only at hb
    rw [← heq] at hb
    change _ ≤ A.card + _
    omega
  obtain ⟨q,hq,h,hh⟩ := change_pair hu hp he hs hab
  obtain ⟨i,hi,hi'⟩ := hn q hq
  obtain ⟨hiA,hb⟩ := h i hi hi'
  have ht : ∀ z ∈ K, z ≠ i → q (u (z,false)) ≠ q (u (z,true)) :=
    fun z hz hz' h' => hz' (card_le_one.mp (not_lt.mp hm) z (h z hz h').1 i hiA)
  have hall (c : I) (hc : c ∈ univ.erase b) : 1 ≤ (between K u p b c).card := by
    have hcb := (mem_erase.mp hc).1
    rcases eq_or_ne c a with rfl|hca
    · obtain ⟨hik,t,h₁,h₂⟩ := mem_between.mp hiA
      exact card_pos.mpr ⟨i,mem_between.mpr ⟨hik,!t,h₂,by simpa using h₁⟩⟩
    exact (forced hu hq hb ht hn hcb.symm).trans (card_le_card (hh c hca hcb))
  have H := sum_le_sum hall
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ b),card_univ] at H
  omega

/-- A failure would give at least min(k,4) contributions for
every color other than a. A separated pair supplies only two. -/
theorem count_forced (hj : j ∈ K)
    (hu : Function.Injective u) (hp : ∀ i, Connected g (D.filter fun e => p e = i))
    (he : ∀ t, p (u (j,t)) = a)
    (hs : ∀ i ∈ K, i ≠ j → p (u (i,false)) ≠ p (u (i,true)))
    (hn : ∀ q : E → I, (∀ i, Connected g (D.filter fun e => q e = i)) →
      ∃ i ∈ K, q (u (i,false)) = q (u (i,true))) :
    (Fintype.card I - 1) * min (Fintype.card I) 4 + 2 ≤ 2 * K.card := by
  have h := sum_le_sum (s := univ.erase a) (fun b hb =>
    charge hu hp he hs hn (mem_erase.mp hb).1.symm)
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    sum_add_distrib,add_comm, sum_erase_add _ _ (mem_univ a)] at h
  exact (Nat.add_le_add_right h 2).trans (count_pairs hj he)

#print axioms count_forced

/-- In a partition into k connected classes, separate up to one
prescribed pair for k=2, three for k=3 and 2k−2 for k≥4.
The pairs have disjoint edge sets. -/
theorem separate_pairs (K : Finset J) (hu : Function.Injective u)
    (hp : ∀ i, Connected g (D.filter fun e => p e = i))
    (hk : 2 * K.card ≤ (Fintype.card I - 1) * min (Fintype.card I) 4) :
    ∃ q : E → I, (∀ i, Connected g (D.filter fun e => q e = i)) ∧
      ∀ i ∈ K, q (u (i,false)) ≠ q (u (i,true)) := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨p,hp,by simp⟩
  | @insert j K hj ih =>
    obtain ⟨q,hq,hs⟩ := ih ((Nat.mul_le_mul_left 2
      (card_le_card (subset_insert j K))).trans hk)
    by_cases he : q (u (j,false)) = q (u (j,true))
    · refine Classical.byContradiction fun hn => ?_
      push_neg at hn
      have hh := count_forced (mem_insert_self j K) hu hq
        (a := q (u (j,true))) (by intro t; cases t <;> simp [he])
        (fun i hi h => hs i ((mem_insert.mp hi).resolve_left h)) hn
      omega
    exact ⟨q,hq,by simpa [he] using hs⟩

#print axioms separate_pairs

end
end RailBridge.Precolor
