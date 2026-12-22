import OverlapCuts
import IncidenceFlow
import BinaryAvoidance

/-!
# A split graph for two overlap values

Split two vertices in one factor. The split graph supports a flow with two
specified overlap values.
-/

namespace RailBridge.Binary

open Finset Paired

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : E → ZMod 2}

/-- Split a vertex only in color one. -/
def splitVertex (s t : V) (c : ZMod 2) (v : V) : V ⊕ Bool :=
  if c = 1 ∧ v = s then Sum.inr false
  else if c = 1 ∧ v = t then Sum.inr true
  else Sum.inl v

/-- Replace the two ends by their split vertices. -/
def splitEnds (g : E → V × V) (x : E → ZMod 2) (s t : V) (e : E) :
    (V ⊕ Bool) × (V ⊕ Bool) :=
  (splitVertex s t (x e) (g e).1, splitVertex s t (x e) (g e).2)

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_injective : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> simp [bit]

omit [DecidableEq E] in
/-- A split at two vertices keeps the graph connected. -/
theorem split_connected (hg : Quartic g)
    (hxcut : ∀ u w, OnParts g x 0 u → OnParts g x 1 w →
      (∀ v, u v = w v) ∨ 4 ≤ (univ.filter fun v => u v ≠ w v).card)
    (s t : V) (hst : s ≠ t) : Connected (splitEnds g x s t) univ := by
  intro f hf i j
  let u : V → ZMod 2 := fun v => bit (f (Sum.inl v))
  let w : V → ZMod 2 := fun v => bit (f (splitVertex s t 1 v))
  have hu : OnParts g x 0 u := by
    intro e he
    apply sub_eq_zero.mpr
    apply congrArg bit
    simpa [splitEnds, splitVertex, he] using hf e (mem_univ e)
  have hw : OnParts g x 1 w := by
    intro e he
    apply sub_eq_zero.mpr
    simpa [splitEnds, w, he] using congrArg bit (hf e (mem_univ e))
  have huw : ∀ v, u v = w v := by
    rcases hxcut u w hu hw with h | h
    · exact h
    · have hsub : (univ.filter fun v => u v ≠ w v) ⊆ {s, t} := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        by_cases hs' : v = s
        · simp [hs']
        by_cases ht' : v = t
        · simp [ht']
        exact (hv (by simp [u, w, splitVertex, hs', ht'])).elim
      have hcard : (univ.filter fun v => u v ≠ w v).card ≤ 2 := by
        calc
          _ ≤ ({s, t} : Finset V).card := card_le_card hsub
          _ = 2 := card_pair hst
      omega
  have hu_edge (e : E) : u (g e).1 = u (g e).2 := by
    generalize hxe : x e = c
    fin_cases c
    · exact sub_eq_zero.mp (hu e hxe)
    · rw [huw, huw]
      exact sub_eq_zero.mp (hw e hxe)
  have hf_inl : ∀ a b, f (Sum.inl a) = f (Sum.inl b) :=
    connected_of_four_cuts hg.cuts (fun v => f (Sum.inl v))
      (fun e _ => bit_injective (hu_edge e))
  have hs : f (Sum.inr false) = f (Sum.inl s) := by
    apply bit_injective
    simpa [u, w, splitVertex] using (huw s).symm
  have ht : f (Sum.inr true) = f (Sum.inl t) := by
    apply bit_injective
    simpa [u, w, splitVertex, hst.symm] using (huw t).symm
  have hall (q : V ⊕ Bool) : f q = f (Sum.inl s) := by
    cases q with
    | inl a => exact hf_inl a s
    | inr b =>
        cases b
        · exact hs
        · exact ht.trans (hf_inl t s)
  exact (hall i).trans (hall j).symm

/-- A split at two vertices increases each repair rank by at most two. -/
theorem split_repairRank (hg : Quartic g)
    (hxcut : ∀ u w, OnParts g x 0 u → OnParts g x 1 w →
      (∀ v, u v = w v) ∨ 4 ≤ (univ.filter fun v => u v ≠ w v).card)
    (s t : V) (hst : s ≠ t) (P : Finset E) :
    repairRank (splitEnds g x s t) ∅ P ≤ repairRank g ∅ P + 2 := by
  let hsplit := split_connected hg hxcut s t hst
  obtain ⟨L, hL, hLrank⟩ := repair_rank_labels hsplit ∅ P
  let Q := ↥(univ.image L)
  let l (v : V ⊕ Bool) : Q := ⟨L v, mem_image_of_mem L (mem_univ v)⟩
  let a (b : Bool) := l (Sum.inl (if b then t else s))
  obtain ⟨M, hm, hbound⟩ :=
    finite_label_merge (univ : Finset Bool) (fun b => l (Sum.inr b)) a
  let q (v : V) := M (l (Sum.inl v))
  have hfalse : M (l (Sum.inr false)) = q s := hm false (mem_univ _)
  have htrue : M (l (Sum.inr true)) = q t := hm true (mem_univ _)
  have hvertex (v : V) : M (l (splitVertex s t 1 v)) = q v := by
    by_cases hs' : v = s
    · subst v
      simpa [splitVertex] using hfalse
    by_cases ht' : v = t
    · subst v
      simpa [splitVertex, hst.symm] using htrue
    simp [q, splitVertex, hs', ht']
  have hq : ∀ e, e ∉ P → q (g e).1 = q (g e).2 := by
    intro e he
    have hLe : l (splitEnds g x s t e).1 = l (splitEnds g x s t e).2 :=
      Subtype.ext (hL e (by simp [he]))
    generalize hxe : x e = c
    fin_cases c
    · simpa [q, splitEnds, splitVertex, hxe] using congrArg M hLe
    · calc
        q (g e).1 = M (l (splitVertex s t 1 (g e).1)) := (hvertex (g e).1).symm
        _ = M (l (splitVertex s t 1 (g e).2)) := by
          simpa [splitEnds, hxe] using congrArg M hLe
        _ = q (g e).2 := hvertex (g e).2
  have hsub : univ.image M ⊆ univ.image q := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    obtain ⟨v, _, hv⟩ := mem_image.mp b.2
    rw [← show l v = b from Subtype.ext hv]
    cases v with
    | inl v => exact mem_image.mpr ⟨v, mem_univ v, rfl⟩
    | inr b =>
        cases b
        · exact mem_image.mpr ⟨s, mem_univ s, hfalse.symm⟩
        · exact mem_image.mpr ⟨t, mem_univ t, htrue.symm⟩
  letI : Nonempty V := ⟨s⟩
  let f := Function.invFun q ∘ q
  have hf (e) (he : e ∈ (∅ : Finset E) ∨ e ∉ P) : f (g e).1 = f (g e).2 :=
    congrArg (Function.invFun q) (hq e (by simpa using he))
  have hqrank := labels_le_repair_rank (connected_of_four_cuts hg.cuts) f hf
  have hqf : univ.image q ⊆ (univ.image f).image q := by
    intro b hb
    obtain ⟨v, _, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨f v, mem_image_of_mem f (mem_univ v),
      Function.invFun_eq ⟨v, rfl⟩⟩
  have hcard := (card_le_card (hsub.trans hqf)).trans card_image_le
  simp only [Q, Fintype.card_coe, card_univ, Fintype.card_bool] at hbound
  rw [← hLrank]
  omega

private def unsplit (s t : V) : V ⊕ Bool → V
  | Sum.inl v => v
  | Sum.inr false => s
  | Sum.inr true => t

omit [Fintype V] in
private theorem unsplit_splitVertex (s t : V) (hst : s ≠ t) (c : ZMod 2) (v : V) :
    unsplit s t (splitVertex s t c v) = v := by
  by_cases hc : c = 1
  · by_cases hs : v = s
    · simp [splitVertex, unsplit, hc, hs]
    · by_cases ht : v = t
      · simp [splitVertex, unsplit, hc, hs, ht, hst.symm]
      · simp [splitVertex, unsplit, hc, hs, ht]
  · simp [splitVertex, unsplit, hc]

omit [Fintype V] in
private theorem splitVertex_false_iff (s t v : V) (hst : s ≠ t) :
    splitVertex s t 1 v = Sum.inr false ↔ v = s := by
  by_cases hs : v = s
  · simp [splitVertex, hs]
  by_cases ht : v = t
  · simp [splitVertex, hs, ht, hst.symm]
  · simp [splitVertex, hs, ht]

omit [Fintype V] in
private theorem splitVertex_true_iff (s t v : V) (hst : s ≠ t) :
    splitVertex s t 1 v = Sum.inr true ↔ v = t := by
  by_cases hs : v = s
  · simp [splitVertex, hs, hst]
  by_cases ht : v = t
  · simp [splitVertex, hs, ht, hst.symm]
  · simp [splitVertex, hs, ht]

omit [Fintype V] [DecidableEq E] in
private theorem split_star_one (s t : V) (hst : s ≠ t) :
    Paired.star (splitEnds g x s t) (Sum.inr false) =
      (Paired.star g s).filter fun e => x e = 1 := by
  ext e
  generalize hxe : x e = c
  fin_cases c
  · simp [Paired.star, splitEnds, splitVertex, hxe]
  · simp [Paired.star, splitEnds, hxe, splitVertex_false_iff s t _ hst]

omit [Fintype V] [DecidableEq E] in
private theorem split_star_two (s t : V) (hst : s ≠ t) :
    Paired.star (splitEnds g x s t) (Sum.inr true) =
      (Paired.star g t).filter fun e => x e = 1 := by
  ext e
  generalize hxe : x e = c
  fin_cases c
  · simp [Paired.star, splitEnds, splitVertex, hxe]
  · simp [Paired.star, splitEnds, hxe, splitVertex_true_iff s t _ hst]

/-- A connected split set supports the specified overlap values at its split vertices. -/
theorem split_flow (s t : V) (hst : s ≠ t) {F : Finset E}
    (hF : Connected (splitEnds g x s t) F) (y0 : E → ZMod 2) :
    ∃ y, (∀ e ∉ F, y e = y0 e) ∧ Flow g y ∧
      overlap g x y s = 1 ∧ overlap g x y t = 0 := by
  let h : E → (V ⊕ Bool) × (V ⊕ Bool) := splitEnds g x s t
  let base : V ⊕ Bool → ZMod 2 := fun v => ∑ e ∈ star h v, y0 e
  let target : V ⊕ Bool → ZMod 2 := fun v =>
    if v = Sum.inl s ∨ v = Sum.inr false then 1 else 0
  let q : V ⊕ Bool → ZMod 2 := fun v => base v + target v
  have hbase : ∑ v, base v = 0 := by
    have hsum := star_boundary (g := h) y0 (fun _ => (1 : ZMod 2))
    simpa [base, diff] using hsum
  have htarget : ∑ v, target v = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    have hleft : (∑ v : V, target (Sum.inl v)) = 1 := by simp [target]
    rw [hleft]
    simp [target, CharTwo.add_self_eq_zero]
  have hqsum : ∑ v, q v = 0 := by
    simp [q, sum_add_distrib, hbase, htarget]
  let D := Fᶜ
  have horth (u : V ⊕ Bool → ZMod 2)
      (hu : ∀ e ∈ univ \ D, diff h u e = 0) : ∑ v, q v * u v = 0 := by
    have hconst : ∀ a b, u a = u b := by
      intro a b
      have hc := hF (fun v => decide (u v = 0)) (fun e he => by
        have he' : e ∈ univ \ D := by simp [D, he]
        have hue : u (h e).1 = u (h e).2 := sub_eq_zero.mp (hu e he')
        change decide (u (h e).1 = 0) = decide (u (h e).2 = 0)
        rw [hue]) a b
      generalize ha : u a = av at hc ⊢
      generalize hb' : u b = bv at hc ⊢
      fin_cases av <;> fin_cases bv <;> simp_all
    calc
      (∑ v, q v * u v) = ∑ v, q v * u (Sum.inl s) := by
        apply sum_congr rfl
        intro v _
        rw [hconst v (Sum.inl s)]
      _ = (∑ v, q v) * u (Sum.inl s) := by rw [sum_mul]
      _ = 0 := by rw [hqsum, zero_mul]
  obtain ⟨d, hdD, hd⟩ := Uniform.marked_boundary (g := h) D q horth
  let y : E → ZMod 2 := fun e => y0 e + d e
  have hdstar (v : V ⊕ Bool) : ∑ e ∈ star h v, d e = q v := by
    rw [← star_value (g := h) d v, hd]
    simp
  have hflow : Flow g y := by
    intro u
    let lift : V ⊕ Bool → ZMod 2 := fun v => u (unsplit s t v)
    have hdiff (e : E) : diff h lift e = diff g u e := by
      simp [h, splitEnds, diff, lift, unsplit_splitVertex s t hst]
    have htarget_lift : ∑ v, target v * lift v = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      have hleft : (∑ v : V, target (Sum.inl v) * lift (Sum.inl v)) = u s := by
        simp [target, lift, unsplit]
      rw [hleft]
      simp [target, lift, unsplit, CharTwo.add_self_eq_zero]
    have hbase_lift : (∑ v, base v * lift v) = ∑ e, y0 e * diff g u e := by
      rw [star_boundary]
      apply sum_congr rfl
      intro e _
      rw [hdiff]
    have hq_lift : (∑ v, q v * lift v) = ∑ e, y0 e * diff g u e := by
      simp only [q, add_mul, sum_add_distrib]
      rw [hbase_lift, htarget_lift, add_zero]
    simp only [y, add_mul, sum_add_distrib]
    have hd_lift : (∑ e, d e * diff g u e) = ∑ v, q v * lift v := by
      calc
        _ = ∑ e, d e * diff h lift e := by
          apply sum_congr rfl
          intro e _
          rw [hdiff]
        _ = _ := hd lift
    rw [hd_lift, hq_lift, CharTwo.add_self_eq_zero]
  have hoverlap (v : V) :
      overlap g x y v = ∑ e ∈ (star g v).filter (fun e => x e = 1), y e := by
    unfold overlap
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    generalize hxe : x e = c
    fin_cases c <;> simp [hxe]
  have hsplit_s := split_star_one (g := g) (x := x) s t hst
  have hsplit_t := split_star_two (g := g) (x := x) s t hst
  have hs : overlap g x y s = 1 := by
    rw [hoverlap, ← hsplit_s]
    simp only [y, sum_add_distrib]
    change (∑ e ∈ star h (Sum.inr false), y0 e) +
      (∑ e ∈ star h (Sum.inr false), d e) = 1
    rw [hdstar]
    change base (Sum.inr false) + q (Sum.inr false) = 1
    rw [show q (Sum.inr false) = base (Sum.inr false) + target (Sum.inr false) from rfl]
    rw [show target (Sum.inr false) = 1 by simp [target]]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have ht : overlap g x y t = 0 := by
    rw [hoverlap, ← hsplit_t]
    simp only [y, sum_add_distrib]
    change (∑ e ∈ star h (Sum.inr true), y0 e) +
      (∑ e ∈ star h (Sum.inr true), d e) = 0
    rw [hdstar]
    change base (Sum.inr true) + q (Sum.inr true) = 0
    rw [show q (Sum.inr true) = base (Sum.inr true) + target (Sum.inr true) from rfl]
    rw [show target (Sum.inr true) = 0 by simp [target]]
    rw [add_zero, CharTwo.add_self_eq_zero]
  refine ⟨y, ?_, hflow, hs, ht⟩
  intro e he
  simp [y, hdD e (by simp [D, he])]

#print axioms split_connected
#print axioms split_repairRank
#print axioms split_flow

end
end RailBridge.Binary
