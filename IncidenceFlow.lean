import BinaryAvoidance
import FlowBoundary
import RepairLaw
import SaturatedForest

/-!
# Connected binary flows with reserved edges

Four-edge cuts give two disjoint connected spanning edge sets.
A correction in the second set makes the first set and one reserved edge even.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {h : E → V × V}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem connected_of_four_cuts
    (h4 : ∀ b : V → Bool, PathSubtour.Nonconstant b → 4 ≤ boundary h b) :
    Connected h univ := by
  intro b hb u v
  by_contra huv
  have hcut := h4 b ⟨u, v, huv⟩
  have hz : boundary h b = 0 := by
    unfold boundary
    apply sum_eq_zero
    intro e _
    simp [jump, hb e (mem_univ e)]
  omega

private theorem reserved_repair_rank
    (h4 : ∀ b : V → Bool, PathSubtour.Nonconstant b → 4 ≤ boundary h b)
    {s t : E} (hst : s ≠ t) (hall : Connected h univ) (P : Finset E) :
    2 * repairRank h ∅ P ≤ ∑ e ∈ P, if e = s ∨ e = t then 0 else 1 := by
  letI : Nonempty V := ⟨(h s).1⟩
  obtain ⟨f, hf, hr⟩ := repair_rank_labels hall ∅ P
  by_cases hm : (univ.image f).card ≤ 1
  · omega
  have hpart := count_crossing_edges h4 P f (fun e he => hf e (by simp [he]))
    (lt_of_not_ge hm)
  let R : Finset E := {s, t}
  have hsum : (∑ e ∈ P, if e = s ∨ e = t then 0 else 1) = (P \ R).card := by
    calc
      (∑ e ∈ P, if e = s ∨ e = t then 0 else 1) =
          (P.filter fun e => ¬ (e = s ∨ e = t)).card := by
            rw [card_filter]
            apply sum_congr rfl
            intro e _
            by_cases he : e = s ∨ e = t <;> simp [he]
      _ = (P \ R).card := by
            congr 1
            ext e
            simp [R]
  have hinter : (P ∩ R).card ≤ 2 := by
    calc
      (P ∩ R).card ≤ R.card := card_le_card inter_subset_right
      _ = 2 := card_pair hst
  have hsplit := card_sdiff_add_card_inter P R
  rw [← hr, hsum]
  omega

/-- Two disjoint connected edge sets do not use the two reserved edges. -/
theorem reserved_trees
    (h4 : ∀ b : V → Bool, PathSubtour.Nonconstant b → 4 ≤ boundary h b)
    {s t : E} (hst : s ≠ t) :
    ∃ W : Bool → Finset E, (∀ i, Connected h (W i)) ∧
      Disjoint (W false) (W true) ∧
      (∀ i, s ∉ W i) ∧ ∀ i, t ∉ W i := by
  let cap : E → ℕ := fun e => if e = s ∨ e = t then 0 else 1
  have hall := connected_of_four_cuts h4
  obtain ⟨W, hW, huse⟩ := repair_pack
    (g := fun _ : Bool => h) (S := fun _ => ∅) (b := cap)
    (fun _ => hall) (fun P => by
      rw [Fintype.sum_bool, ← two_mul]
      exact reserved_repair_rank h4 hst hall P)
  have hconn (i : Bool) : Connected h (W i) := by
    simpa using hW i
  have hs (i : Bool) : s ∉ W i := by
    intro hsi
    have hu := huse s
    rw [Fintype.sum_bool] at hu
    cases i
    · by_cases ho : s ∈ W true <;> simp [cap, hsi, ho] at hu
    · by_cases ho : s ∈ W false <;> simp [cap, hsi, ho] at hu
  have ht (i : Bool) : t ∉ W i := by
    intro hti
    have hu := huse t
    rw [Fintype.sum_bool] at hu
    cases i
    · by_cases ho : t ∈ W true <;> simp [cap, hti, ho] at hu
    · by_cases ho : t ∈ W false <;> simp [cap, hti, ho] at hu
  refine ⟨W, hconn, ?_, hs, ht⟩
  rw [disjoint_left]
  intro e he0 he1
  have hu := huse e
  rw [Fintype.sum_bool] at hu
  simp [he0, he1, cap] at hu
  split at hu <;> omega

/-- Give a connected binary flow with specified values on two distinct edges. -/
theorem incidence_flow
    (h4 : ∀ b : V → Bool, PathSubtour.Nonconstant b → 4 ≤ boundary h b)
    {s t : E} (hst : s ≠ t) :
    ∃ z : E → ZMod 2, Binary.Flow h z ∧ z s = 1 ∧ z t = 0 ∧
      Connected h (univ.filter fun e => z e = 1) := by
  classical
  obtain ⟨W, hW, hdisj, hs, ht⟩ := reserved_trees h4 hst
  let S := insert s (W false)
  let D := (W true)ᶜ
  let q : V → ZMod 2 := fun v =>
    ∑ e ∈ Paired.star h v, if e ∈ S then 1 else 0
  have hconst (u : V → ZMod 2)
      (hu : ∀ e ∈ univ \ D, Binary.diff h u e = 0) : ∀ a b, u a = u b := by
    have hzero : ∀ e ∈ W true, Binary.diff h u e = 0 := by
      intro e he
      apply hu e
      simp [D, he]
    have hbool : ∀ a b, decide (u a = 0) = decide (u b = 0) := by
      apply hW true (fun v => decide (u v = 0))
      intro e he
      have heq : u (h e).1 = u (h e).2 := sub_eq_zero.mp (hzero e he)
      rw [heq]
    intro a b
    have hab := hbool a b
    generalize ha : u a = x at hab ⊢
    generalize hb : u b = y at hab ⊢
    fin_cases x <;> fin_cases y <;> simp_all
  have hdot (u : V → ZMod 2) :
      (∑ v, q v * u v) = ∑ e ∈ S, Binary.diff h u e := by
    unfold q
    rw [Binary.star_boundary]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    simp
  have hq (u : V → ZMod 2)
      (hu : ∀ e ∈ univ \ D, Binary.diff h u e = 0) : ∑ v, q v * u v = 0 := by
    rw [hdot]
    apply sum_eq_zero
    intro e _
    exact sub_eq_zero.mpr (hconst u hu _ _)
  obtain ⟨y, hyD, hy⟩ := Uniform.marked_boundary (g := h) D q hq
  let z : E → ZMod 2 := fun e => (if e ∈ S then 1 else 0) + y e
  have hflow : Binary.Flow h z := by
    intro u
    simp only [z, add_mul, sum_add_distrib]
    have hbase : (∑ e, (if e ∈ S then 1 else 0) * Binary.diff h u e) =
        ∑ e ∈ S, Binary.diff h u e := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      simp
    rw [hbase, hy u, hdot u]
    exact CharTwo.add_self_eq_zero _
  have hsD : s ∈ D := by
    simp [D, hs true]
  have htD : t ∈ D := by
    simp [D, ht true]
  have hzs : z s = 1 := by
    simp [z, S, hyD s hsD]
  have hzt : z t = 0 := by
    have hts : t ∉ S := by simp [S, hst.symm, ht false]
    simp [z, hts, hyD t htD]
  refine ⟨z, hflow, hzs, hzt, connected_mono (hW false) ?_⟩
  intro e he
  have heD : e ∈ D := by
    have hen : e ∉ W true := fun het => Finset.disjoint_left.mp hdisj he het
    simp [D, hen]
  apply mem_filter.mpr
  exact ⟨mem_univ e, by simp [z, S, he, hyD e heD]⟩

#print axioms reserved_trees
#print axioms incidence_flow

end

end RailBridge

/-!
# Spanning trees in a connected binary flow

Remove a specified edge from the support. Select a spanning tree.
The other edges correct parity. For minimal supports they give a forest.
-/

namespace RailBridge.Binary

open Finset

noncomputable section

variable {V E : Type} [Fintype E] {g : E → V × V} {x : E → ZMod 2}
    {s : E}

/-- A cut cannot contain only one edge of a flow. -/
private theorem Flow.last_edge (hf : Flow g x) (hs : x s = 1) {b : V → Bool}
    (hb : ∀ e, e ≠ s → x e = 1 → b (g e).1 = b (g e).2) :
    b (g s).1 = b (g s).2 := by
  classical
  let f (v : V) : ZMod 2 := if b v then 1 else 0
  have hz := hf f
  rw [sum_eq_single_of_mem s (mem_univ s), hs, one_mul] at hz
  · exact (show ∀ i j : Bool, (if i then 1 else 0) - (if j then 1 else 0) = (0 : ZMod 2) →
      i = j by decide) _ _ hz
  intro e _ he
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x e) with h|h
  · rw [h,zero_mul]
  · simp [diff,f,hb e he h]

variable [DecidableEq E]

theorem Flow.erase_connected (hf : Flow g x)
    (hc : Connected g (univ.filter fun e => x e = 1)) (s : E) :
    Connected g ((univ.filter fun e => x e = 1).erase s) := by
  intro b hb
  apply hc b
  intro e he
  by_cases h : e = s
  · subst e
    exact hf.last_edge (mem_filter.mp he).2 fun f hfs hf1 =>
      hb f (mem_erase.mpr ⟨hfs,mem_filter.mpr ⟨mem_univ f,hf1⟩⟩)
  exact hb e (mem_erase.mpr ⟨h,he⟩)

/-- A binary flow on a tree vanishes. -/
theorem Flow.tree_zero {T : Finset E} (hf : Flow g x) (hc : Connected g T)
    (hm : ∀ e ∈ T, ¬Connected g (T.erase e)) (hd : ∀ e ∉ T, x e = 0) (e : E) :
    x e = 0 := by
  by_contra h
  have he : e ∈ T := by_contra fun he => h (hd e he)
  have h1 : x e = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ h
  apply hm e he
  intro b hb
  apply hc b
  intro a ha
  by_cases heq : a = e
  · subst a
    apply hf.last_edge h1
    intro f hfe hf1
    have hft : f ∈ T := by_contra fun hn => zero_ne_one ((hd f hn).symm.trans hf1)
    exact hb f (mem_erase.mpr ⟨hfe,hft⟩)
  exact hb a (mem_erase.mpr ⟨heq,ha⟩)

/-- Remove the reserved edge and a spanning tree.
The overlap is minimal by inclusion if and only if each such remainder is acyclic. -/
theorem Flow.minimal_iff (hf : Flow g x) (hs : x s = 1) :
    (∀ y, Flow g y → y s = 1 → (∀ e, x e = 0 → y e = 0) →
      Connected g (univ.filter fun e => y e = 1) → y = x) ↔
    (∀ T ⊆ (univ.filter fun e => x e = 1).erase s, Connected g T →
      (∀ e ∈ T, ¬Connected g (T.erase e)) →
      ∀ w, Flow g w → w s = 0 → (∀ e ∈ T, w e = 0) →
        (∀ e, x e = 0 → w e = 0) → ∀ e, w e = 0) := by
  constructor
  · intro hm T hT hconn _ w hw hs0 hT0 hout
    have hc' : Connected g (univ.filter fun e => x e + w e = 1) := by
      refine connected_mono hconn ?_
      intro e he
      have hx := (mem_filter.mp (mem_erase.mp (hT he)).2).2
      simp [hx,hT0 e he]
    have eq := hm _ (hf.add hw) (by simp [hs,hs0]) (fun e he => by simp [he,hout e he]) hc'
    exact fun e => add_left_cancel (show x e + w e = x e + 0 by simpa using congrFun eq e)
  · intro h y hy hys hsub hconn
    obtain ⟨T,ht,hcT,hmT⟩ := exists_minimal_connecting (T := ∅)
      (F := (univ.filter fun e => y e = 1).erase s) (g := g)
      (by simpa using hy.erase_connected hconn s)
    simp only [union_empty] at hcT hmT
    have inc (e) (he : y e = 1) : x e = 1 :=
      (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ fun h0 =>
        zero_ne_one ((hsub e h0).symm.trans he)
    have ht' : T ⊆ (univ.filter fun e => x e = 1).erase s := by
      intro e he
      obtain ⟨hne,hy1⟩ := mem_erase.mp (ht he)
      exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,inc e (mem_filter.mp hy1).2⟩⟩
    have h0 := h T ht' hcT hmT _ (hf.add hy)
      (by simp [hs,hys,CharTwo.add_self_eq_zero])
      (fun e he => by
        have hy1 := (mem_filter.mp (mem_erase.mp (ht he)).2).2
        simp [inc e hy1,hy1,CharTwo.add_self_eq_zero])
      (fun e he => by simp [he,hsub e he])
    funext e
    exact (show ∀ a b : ZMod 2, a+b=0 → b=a by decide) _ _ (h0 e)

/-- In a forest, the edge count plus the component count equals the vertex count. -/
private theorem card_of_no_flow [Fintype V] [DecidableEq V] {D : Finset E}
    (h : ∀ w, Flow g w → (∀ e ∉ D, w e = 0) → ∀ e, w e = 0) :
    D.card + (Uniform.clusters g D univ).parts.card = Fintype.card V := by
  classical
  have hn := Uniform.binary_count g Dᶜ
  have heq : (univ.filter fun w : E → ZMod 2 =>
      (∀ u : V → ZMod 2, ∑ e, w e * diff g u e = 0) ∧
      ∀ e ∈ Dᶜ, w e = 0) = {0} := by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_compl,mem_singleton]
    constructor
    · rintro ⟨hf,hw⟩
      exact funext (h w hf hw)
    · rintro rfl
      simp
  rw [heq,card_singleton,one_mul,← compl_eq_univ_sdiff,compl_compl] at hn
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2) hn).symm

/-- The number of correction edges equals the overlap size minus the node count. -/
theorem Flow.correction_tree [Fintype V] [DecidableEq V]
    (hf : Flow g x) (hs : x s = 1) (hc : Connected g (univ.filter fun e => x e = 1)) :
    ∃ T ⊆ (univ.filter fun e => x e = 1).erase s, Connected g T ∧
      (∀ e ∈ T, ¬Connected g (T.erase e)) ∧
      ((univ.filter fun e => x e = 1).erase s \ T).card + Fintype.card V =
        (univ.filter fun e => x e = 1).card := by
  letI : Nonempty V := ⟨(g s).1⟩
  let R := univ.filter fun e => x e = 1
  obtain ⟨T,ht,hcT,hmT⟩ := exists_minimal_connecting (T := ∅) (F := R.erase s) (g := g)
    (by simpa using hf.erase_connected hc s)
  simp only [union_empty] at hcT hmT
  refine ⟨T,ht,hcT,hmT,?_⟩
  have htcard := card_of_no_flow (g := g) (D := T)
    (fun _ hw => hw.tree_zero hcT hmT)
  have hj : (Uniform.clusters g T univ).parts.card = 1 :=
    (Uniform.joins_iff univ_nonempty).mp fun u _ v _ b hb =>
      hcT b (fun e he => hb e (mem_inter.mpr
        ⟨he,Uniform.mem_inside.mpr ⟨mem_univ _,mem_univ _⟩⟩)) u v
  rw [hj] at htcard
  have hsR : s ∈ R := mem_filter.mpr ⟨mem_univ _,hs⟩
  have hsplit := card_sdiff_add_card_eq_card ht
  change (R.erase s \ T).card + Fintype.card V = R.card
  rw [← htcard, ← add_assoc, hsplit, card_erase_add_one hsR]

/-- A minimal connected overlap through a nonloop on n nodes has at most 2n - 2 edges. -/
theorem Flow.card_of_minimal [Fintype V] [DecidableEq V]
    (hf : Flow g x) (hs : x s = 1) (hne : (g s).1 ≠ (g s).2)
    (hc : Connected g (univ.filter fun e => x e = 1))
    (hmin : ∀ y, Flow g y → y s = 1 → (∀ e, x e = 0 → y e = 0) →
      Connected g (univ.filter fun e => y e = 1) → y = x) :
    (univ.filter fun e => x e = 1).card + 2 ≤ 2 * Fintype.card V := by
  letI : Nonempty V := ⟨(g s).1⟩
  let R := univ.filter fun e => x e = 1
  have hsR : s ∈ R := mem_filter.mpr ⟨mem_univ _,hs⟩
  obtain ⟨K, hk, hkc, b, hb, hkcard⟩ := cutFee_small_completion (ends := g) {s} R
    (connected_mono hc subset_union_right)
  have him : (univ.image b).card < Fintype.card V := by
    rw [← card_univ]
    refine lt_of_le_of_ne card_image_le ?_
    intro heq
    exact hne ((card_image_iff.mp heq) (mem_univ _) (mem_univ _) (hb s (mem_singleton_self _)))
  let T := {s} ∪ K
  have ht : T ⊆ R := union_subset (singleton_subset_iff.mpr hsR) (hk.trans sdiff_subset)
  have htc : T.card ≤ 1 + K.card := by simpa using card_union_le ({s} : Finset E) K
  have hcorr : (R \ T).card + 1 ≤ Fintype.card V := by
    have hp := (Uniform.clusters g (R \ T) univ).parts_nonempty univ_nonempty.ne_empty
    refine le_trans (Nat.add_le_add_left (card_pos.mpr hp) _) (le_of_eq (card_of_no_flow ?_))
    intro w hw hw0
    have hwT (e) (he : e ∈ T) : w e = 0 :=
      hw0 e fun h => (mem_sdiff.mp h).2 he
    have hwr (e) (he : x e = 0) : w e = 0 :=
      hw0 e fun h => zero_ne_one (he.symm.trans (mem_filter.mp (mem_sdiff.mp h).1).2)
    have heq := hmin _ (hf.add hw) (by simp [hs,hwT s (by simp [T])])
      (fun e he => by simp [he,hwr e he]) (connected_mono hkc (by
        intro e he
        simp [(mem_filter.mp (ht he)).2,hwT e he]))
    intro e
    exact add_left_cancel (show x e + w e = x e + 0 by simpa using congrFun heq e)
  have hsplit := card_sdiff_add_card_eq_card ht
  change R.card + 2 ≤ _
  omega

/-- Each connected support contains an inclusion-minimal one through the specified edge. -/
theorem Flow.minimal_support (hf : Flow g x) (hs : x s = 1)
    (hc : Connected g (univ.filter fun e => x e = 1)) :
    ∃ y, Flow g y ∧ y s = 1 ∧ (∀ e, x e = 0 → y e = 0) ∧
      Connected g (univ.filter fun e => y e = 1) ∧
      ∀ w, Flow g w → w s = 1 → (∀ e, y e = 0 → w e = 0) →
        Connected g (univ.filter fun e => w e = 1) → w = y := by
  classical
  let U := univ.filter fun y : E → ZMod 2 =>
    Flow g y ∧ y s = 1 ∧ (∀ e, x e = 0 → y e = 0) ∧ Connected g (univ.filter fun e => y e = 1)
  have hx : x ∈ U := mem_filter.mpr ⟨mem_univ _, hf, hs, fun _ => id, hc⟩
  obtain ⟨y, hy, hmin⟩ := exists_min_image U
    (fun y => (univ.filter fun e => y e = 1).card) ⟨x,hx⟩
  obtain ⟨hyf,hys,hyx,hyc⟩ := (mem_filter.mp hy).2
  refine ⟨y,hyf,hys,hyx,hyc,?_⟩
  intro w hw hws hwy hwc
  have hwU : w ∈ U :=
    mem_filter.mpr ⟨mem_univ _, hw,hws,fun e he => hwy e (hyx e he),hwc⟩
  have hinc : (univ.filter fun e => w e = 1) ⊆ (univ.filter fun e => y e = 1) := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide)
    exact fun h0 => zero_ne_one ((hwy e h0).symm.trans (mem_filter.mp he).2)
  have heq := eq_of_subset_of_card_le hinc (hmin w hwU)
  funext e
  apply (show ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b by decide)
  simpa using Finset.ext_iff.mp heq e

#print axioms Flow.card_of_minimal
#print axioms Flow.minimal_support
#print axioms Flow.minimal_iff
#print axioms Flow.correction_tree

end
end RailBridge.Binary
