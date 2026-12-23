import SearchLaw.Choice
import PairCore

/-!
# Three connected walks on a shore with four contacts

The first contact is fixed. The other three contacts each occur once.
The parity equation includes the two contact edges and one artificial vertex.
Only the interior edges enter the cost.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V} {t j : E}

omit [DecidableEq E] in
private theorem interior_iff (hl : ∀ e, (g e).1 ≠ (g e).2) (S : Finset V) (e : E) :
    e ∈ inside g S ↔
      (sideGraph g S e).1 ≠ (sideGraph g S e).2 ∧ e ∉ star (sideGraph g S) none := by
  rw [root_star]
  by_cases i : (g e).1 ∈ S <;> by_cases j : (g e).2 ∈ S <;>
    simp [sideGraph,sideVertex,Subtype.ext_iff,i,j,hl e]

private theorem interior_joins (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A F : Finset E} (ha : Away (sideGraph g S) none (A ∪ F))
    (hs : A ∪ F ⊆ univ.filter fun e => (sideGraph g S e).1 ≠ (sideGraph g S e).2) :
    Joins g ((A \ star (sideGraph g S) none) ∪ (F \ star (sideGraph g S) none)) S := by
  intro i hi j hj f hf
  let z := Option.elim' false (fun x : S => f x.val)
  have hz (u) (hu : u ∈ S) : z (sideVertex S u) = f u := by
    rw [side_some S (⟨u,hu⟩ : S)]
    rfl
  have hh : ∀ e ∈ A ∪ F, (sideGraph g S e).1 ≠ none → (sideGraph g S e).2 ≠ none →
      z (sideGraph g S e).1 = z (sideGraph g S e).2 := by
    intro e he h₁ h₂
    have hn : e ∉ star (sideGraph g S) none := by simp [star,h₁,h₂]
    have ht := (interior_iff hl S e).mpr ⟨(mem_filter.mp (hs he)).2,hn⟩
    have hm := mem_inside.mp ht
    change z (sideVertex S (g e).1) = z (sideVertex S (g e).2)
    rw [hz _ hm.1,hz _ hm.2]
    exact hf e (mem_inter.mpr ⟨by simpa [hn] using he,ht⟩)
  exact ha z hh (some ⟨i,hi⟩) (some ⟨j,hj⟩) (by simp) (by simp)

private theorem interior_choice (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A F : Finset E} (he : EvenState (sideGraph g S) A)
    (hc : Connected (sideGraph g S) (A ∪ F))
    (hs : A ∪ F ⊆ univ.filter fun e => (sideGraph g S e).1 ≠ (sideGraph g S e).2)
    (hd : Disjoint F (star (sideGraph g S) none))
    (ht : A ∩ star (sideGraph g S) none = {t,j}) :
    let B := star (sideGraph g S) none
    (A \ B) ∪ (F \ B) ⊆ inside g S ∧ Joins g ((A \ B) ∪ (F \ B)) S ∧
    EvenState (sideGraph g S) ((A \ B) ∪ {t,j}) := by
  intro B
  refine ⟨?_,interior_joins hl (away_pair he hc hd ht) hs,?_⟩
  · intro e h
    rw [interior_iff hl]
    rcases mem_union.mp h with h|h
    · exact ⟨(mem_filter.mp (hs (mem_union_left _ (mem_sdiff.mp h).1))).2,(mem_sdiff.mp h).2⟩
    exact ⟨(mem_filter.mp (hs (mem_union_right _ (mem_sdiff.mp h).1))).2,(mem_sdiff.mp h).2⟩
  rw [← ht,sdiff_union_inter]
  exact he

/-- Require one edge of a four-edge boundary. Each of the three other edges completes
a connected interior walk. Their total cost uses only the prices in the shore. -/
theorem three_shore_choices (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : Quartic (sideGraph g S)) (h6 : SixCuts (sideGraph g S)) (hn : 3 ≤ S.card)
    (ht : t ∈ star (sideGraph g S) none) (w : E → ℝ) {a d : ℝ}
    (hd : 0 ≤ d) (hw : ∀ e ∈ inside g S, a ≤ w e ∧ w e ≤ a+d) :
    ∃ R F : E → Finset E,
      (∀ j ∈ (star (sideGraph g S) none).erase t, R j ∪ F j ⊆ inside g S ∧
        Joins g (R j ∪ F j) S ∧ EvenState (sideGraph g S) (R j ∪ {t,j})) ∧
      (∑ j ∈ (star (sideGraph g S) none).erase t, ((∑ e ∈ R j, w e) + 2 * ∑ e ∈ F j, w e)) ≤
        2 * (∑ e ∈ inside g S, w e) + (S.card - (1:ℝ)) * d := by
  let G := sideGraph g S
  let I := {e : E // (G e).1 ≠ (G e).2}
  let v : I → E := Subtype.val
  let H := fun i : I => G (v i)
  let B := star G none
  have inj : Function.Injective v := Subtype.val_injective
  let k : I := ⟨t,nonloop_of_mem_star ht⟩
  let p (i : I) := if v i ∈ B then 0 else w (v i)
  have hn' : 4 ≤ Fintype.card (Option ↥S) := by
    rw [Fintype.card_option,Fintype.card_coe]; omega
  have h₆ : SixCuts H := by
    intro U h₁ h₂
    rw [show boundary H (fun x => decide (x ∈ U)) = _ from boundary_trim (g := G) _]
    exact h6 U h₁ h₂
  have hst (i) : i ∈ star H none ↔ v i ∈ B := by simp [H,B,star]
  have hinside (i) : v i ∈ inside g S ↔ v i ∉ B := by
    rw [interior_iff hl]
    exact and_iff_right i.property
  obtain ⟨A,F,hp,hcost⟩ := three_choices (trim_quartic hg) (fun i => i.property) h₆ hn'
    ((hst k).mpr ht) p hd (fun i h => if_pos ((hst i).mp h)) (fun i h => by
      have h' := mt (hst i).mpr h
      rw [show p i = _ from if_neg h']
      exact hw _ ((hinside i).mpr h'))
  let lift (Y : Finset I) := Y.image v \ B
  let ext (e : E) : I := if h : (G e).1 ≠ (G e).2 then ⟨e,h⟩ else k
  have hval (i : I) : ext (v i) = i := by simp [ext,v,i.property]
  have hB : (star H none).image v = B := star_trim_image _
  have heq : (star (sideGraph g S) none).erase t = ((star H none).erase k).image v := by
    rw [image_erase inj,hB]
  refine ⟨fun e => lift (A (ext e)),fun e => lift (F (ext e)),?_,?_⟩
  · intro e he
    rw [heq] at he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    simp only [hval]
    obtain ⟨he,hc,hd',hk⟩ := hp i hi
    have hev : EvenState G ((A i).image v) := by
      intro f
      rw [sum_image inj.injOn]
      exact he f
    have hconn : Connected G ((A i).image v ∪ (F i).image v) := by
      rw [← image_union]
      exact fun f hf => hc f (fun j hj => hf _ (mem_image_of_mem _ hj))
    have hsub : (A i).image v ∪ (F i).image v ⊆
        univ.filter (fun e => (G e).1 ≠ (G e).2) := by
      rw [← image_union]
      rintro e he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_univ _,j.property⟩
    have hdis : Disjoint ((F i).image v) B := by
      rw [← hB,disjoint_iff_inter_eq_empty,← image_inter _ _ inj,
        disjoint_iff_inter_eq_empty.mp hd',image_empty]
    have hc' : (A i).image v ∩ B = {t,v i} := by
      rw [← hB,← image_inter _ _ inj,hk,image_insert,image_singleton]
    exact interior_choice hl hev hconn hsub hdis hc'
  have hp' (Y : Finset I) : ∑ e ∈ lift Y, w e = ∑ i ∈ Y, p i := by
    unfold lift
    rw [sdiff_eq_filter,sum_filter,sum_image inj.injOn]
    simp only [p,ite_not]
  have hset : lift univ = inside g S := by
    ext e
    rw [interior_iff hl]
    change e ∈ univ.image v \ B ↔ (G e).1 ≠ (G e).2 ∧ e ∉ B
    simp only [mem_sdiff,and_congr_left_iff]
    intro _
    exact ⟨fun h => by obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact i.property,
      fun h => mem_image.mpr ⟨⟨e,h⟩,mem_univ _,rfl⟩⟩
  rw [heq,sum_image inj.injOn,← hset,hp']
  simp_rw [hval,hp']
  rw [Fintype.card_option,Fintype.card_coe] at hcost
  push_cast at hcost
  linarith only [hcost]

#print axioms three_shore_choices

end
end RailBridge.Paired
