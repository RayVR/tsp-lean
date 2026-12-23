import TraceFee
import TwoShoreRank

/-!
# The repair bound with a prescribed root

After root deletion no two edges disconnect the graph.
A change of colors on an even set can therefore change the sign
on one edge and preserve it on a second edge.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {y : E → Bool} {S : Finset E} {w : E → ℝ}

private theorem avoid_pair (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g) (hc : SixCuts g)
    (o : V) (e d : E) :
    Connected (interior g o) (univ \ (star g none ∪ {e,d})) := by
  intro f hf u v
  by_contra h
  let U := univ.filter fun z => f z = f u
  have hu : U.Nonempty := ⟨u,by simp [U]⟩
  have hv : Uᶜ.Nonempty := ⟨v,by simp [U,Ne.symm h]⟩
  have hl := interior_three hg hc (hc.simple hg h4) o U hu hv
  have hsub : border (interior g o) U ⊆ {e,d} := by
    intro a ha
    have hh : a ∉ star g none := by
      rcases he : g a with ⟨_|i,_|j⟩ <;> simp [star,border,he,interior] at ha ⊢
    by_contra h'
    have he := hf a (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim hh h'⟩)
    exact (mem_border.mp ha) (by simp [U,he])
  have hle := hl.trans (card_le_card hsub)
  have := card_insert_le e ({d} : Finset E)
  rw [card_singleton] at this
  omega

/-- The uniform law gives zero sign correlation on distinct interior edges. -/
theorem root_pair_zero (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g) (hc : SixCuts g)
    (o : V) (y : E → Bool) {e d : E} (h : e ≠ d) (he : e ∉ star g none) :
    (∑ x : RootColors g y, shade (x.val e) * shade (x.val d)) = 0 := by
  obtain ⟨X,hx,hX,hp⟩ := root_correction (R := {e}) o (avoid_pair h4 hg hc o e d)
    (by simp) (by rw [disjoint_iff_inter_eq_empty.mp (by simp [he])]; simp)
  have hz (a) (ha : a ∈ star g none) : decide (a ∈ X) = false := by
    apply decide_eq_false
    intro hm
    rcases mem_union.mp (hX hm) with h'|h'
    · exact he ((mem_singleton.mp h') ▸ ha)
    exact (mem_sdiff.mp h').2 (mem_union_left _ ha)
  have hxe : e ∈ X := hx (mem_singleton_self _)
  have hxd : d ∉ X := fun hd => by simpa [Ne.symm h] using hX hd
  have hs := RootColors.sum_change (y := y) _ hp hz (fun x => shade (x e) * shade (x d))
  have hn (b : Bool) : shade (!b) = -shade b := by cases b <;> simp [shade]
  simp only [hxe,hxd,decide_true,decide_false,Bool.xor_true,Bool.xor_false,hn,
    neg_mul,sum_neg_distrib] at hs
  linarith only [hs]

theorem root_trace_fee (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g) (hc : SixCuts g)
    (o : V) (y : E → Bool) (hw : ∀ e, 0 ≤ w e)
    {k b : ℕ} (hb : b < k) {F : Fin k → Finset E}
    (hf : ∀ j, Connected (interior g o) (S ∪ F j))
    (hcount : ∀ e, (univ.filter fun j => e ∈ F j).card ≤ b) (hS : ∀ e ∈ S, w e = 0) :
    (∑ x : RootColors g y, (fee (interior g o) w (color x.val false) +
      fee (interior g o) w (color x.val true))) ≤
      Fintype.card (RootColors g y) * ((b : ℝ) / k) * fee (interior g o) w ∅ := by
  have hh := trace_fee (p := fun _ : RootColors g y => 1) (x := fun x => x.val)
    (interior_connected hg o) o hw hb hf hcount hS (c := 0) le_rfl zero_le_one
    (fun _ => zero_le_one) (by
      intro e d h he _
      have hne : e ∉ star g none := by
        rcases hh : g e with ⟨_|_,_|_⟩ <;> simp [hh,interior,star] at he ⊢
      simp [root_pair_zero h4 hg hc o y h hne])
  simpa [add_comm] using hh

#print axioms root_pair_zero
#print axioms root_trace_fee

end
end RailBridge.Paired
