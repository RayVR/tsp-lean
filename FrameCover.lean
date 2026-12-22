import CubicFrame
import TriangleDistinct
import RationalSplitCover
import MatchedCutFour
import RepairLaw
import PartitionCharge

/-!
# Frames for cubic incidence systems

A port rotation converts the incidence system to the existing cubic matching model.
Each matching complement has sufficient cut capacity for two disjoint connections.
-/

namespace RailBridge.Branch

open Finset RailBridge.Subdivision CutParityLaw.Triangles

noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E]

/-- Add one to a port index. -/
private def portRotation : Equiv.Perm (Fin 3) where
  toFun j := j + 1
  invFun j := j + 2
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- Apply a cyclic permutation to the three ports at each vertex. -/
def rotation (d : B × Fin 3 ≃ E × Bool) : Equiv.Perm (E × Bool) :=
  d.symm |>.trans ((Equiv.refl B).prodCongr portRotation) |>.trans d

omit [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] in
@[simp] theorem rotation_apply (d : B × Fin 3 ≃ E × Bool) (b : B) (j : Fin 3) :
    rotation d (d (b,j)) = d (b,j + 1) := by
  simp [rotation, portRotation]

omit [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] in
/-- Three port rotations give the identity. -/
theorem rotation_three (d : B × Fin 3 ≃ E × Bool) :
    ∀ p, rotation d (rotation d (rotation d p)) = p := by
  intro p
  obtain ⟨⟨b,j⟩,rfl⟩ := d.surjective p
  simp only [rotation_apply]
  fin_cases j <;> rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] in
/-- A port rotation changes the edge label. -/
theorem rotation_distinct (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d) :
    ∀ p, p.1 ≠ (rotation d p).1 := by
  intro p
  obtain ⟨⟨b,j⟩,rfl⟩ := d.surjective p
  intro h
  rw [rotation_apply] at h
  have hj := (hd b) h
  fin_cases j <;> simp [portRotation] at hj

omit [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] in
private theorem constant_on_ports (d : B × Fin 3 ≃ E × Bool)
    (f : E × Bool → Bool) (hf : ∀ p, f (rotation d p) = f p) :
    ∀ b j, f (d (b,j)) = f (d (b,0)) := by
  intro b j
  fin_cases j
  · rfl
  · simpa using hf (d (b,0))
  · calc
      f (d (b,2)) = f (d (b,1)) := by simpa using hf (d (b,1))
      _ = f (d (b,0)) := by simpa using hf (d (b,0))

omit [Fintype B] [DecidableEq B] [Nonempty B] [DecidableEq E] in
/-- Vertex cuts give three-edge cuts for rotation-invariant labels. -/
theorem rotation_cut_three (d : B × Fin 3 ≃ E × Bool) (hc : ThreeCuts d) :
    ∀ f : E × Bool → Bool, (∀ p, f (rotation d p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun e => f (e,false) ≠ f (e,true)).card := by
  intro f hf hn
  let z : B → Bool := fun b => f (d (b,0))
  have hend (p : E × Bool) : f p = z (d.symm p).1 := by
    obtain ⟨⟨b,j⟩,rfl⟩ := d.surjective p
    simpa [z] using constant_on_ports d f hf b j
  have hnz : PathSubtour.Nonconstant z := by
    obtain ⟨p,q,hpq⟩ := hn
    refine ⟨(d.symm p).1,(d.symm q).1,?_⟩
    intro h
    apply hpq
    rw [hend p,hend q,h]
  have hcard :
      (univ.filter fun e => f (e,false) ≠ f (e,true)) =
        univ.filter fun e => z (cable d e).1 ≠ z (cable d e).2 := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    rw [hend (e,false),hend (e,true)]
    rfl
  rw [hcard]
  exact hc z hnz

omit [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] in
private theorem unique_port (d : B × Fin 3 ≃ E × Bool) {M : Finset E}
    (hM : Matching (rotation d) M) (b : B) :
    ∃! j : Fin 3, (d (b,j)).1 ∈ M := by
  have h := hM (d (b,0))
  simp only [Hits, rotation_apply] at h
  norm_num at h
  by_cases h0 : (d (b,0)).1 ∈ M
  · by_cases h1 : (d (b,1)).1 ∈ M
    · simp [h0,h1] at h
      omega
    · by_cases h2 : (d (b,2)).1 ∈ M
      · simp [h0,h1,h2] at h
      · refine ⟨0,h0,?_⟩
        intro j hj
        fin_cases j <;> simp_all
  · by_cases h1 : (d (b,1)).1 ∈ M
    · by_cases h2 : (d (b,2)).1 ∈ M
      · simp [h0,h1,h2] at h
      · refine ⟨1,h1,?_⟩
        intro j hj
        fin_cases j <;> simp_all
    · by_cases h2 : (d (b,2)).1 ∈ M
      · refine ⟨2,h2,?_⟩
        intro j hj
        fin_cases j <;> simp_all
      · simp [h0,h1,h2] at h

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem complement_cut_four (d : B × Fin 3 ≃ E × Bool) (hc : ThreeCuts d)
    {k : ℕ} (D : Fin (3 * k) → Finset E)
    (hD : ∀ i, Matching (rotation d) (D i))
    (hcount : ∀ e, (univ.filter fun i => e ∈ D i).card = k)
    (i : Fin (3 * k)) (z : B → Bool) (hz : PathSubtour.Nonconstant z)
    (hout : ∀ e, e ∉ D i → z (cable d e).1 = z (cable d e).2) :
    4 ≤ (univ.filter fun e => z (cable d e).1 ≠ z (cable d e).2).card := by
  let f : E × Bool → Bool := fun p => z (d.symm p).1
  have hfix (p : E × Bool) : f p = f (rotation d p) := by
    obtain ⟨⟨b,j⟩,rfl⟩ := d.surjective p
    simp [f]
  have hnon : PathSubtour.Nonconstant f := by
    obtain ⟨u,v,huv⟩ := hz
    refine ⟨d (u,0),d (v,0),?_⟩
    simpa [f] using huv
  have houtside (e : E) (he : e ∉ D i) : f (e,false) = f (e,true) := by
    simpa [f, cable] using hout e he
  have hthree : ∀ f : E × Bool → Bool, PathSubtour.Nonconstant f →
      (∀ p, f p = f (rotation d p)) →
      3 ≤ (univ.filter fun e => f (e,false) ≠ f (e,true)).card := by
    intro g hg hrotate
    exact rotation_cut_three d hc g (fun p => (hrotate p).symm) hg
  have h := matched_cut_four hthree D hD hcount i f hnon hfix houtside
  simpa [f, cable] using h

private theorem matching_repairs (d : B × Fin 3 ≃ E × Bool) (hc : ThreeCuts d)
    {k : ℕ} (D : Fin (3 * k) → Finset E)
    (hD : ∀ i, Matching (rotation d) (D i))
    (hcount : ∀ e, (univ.filter fun i => e ∈ D i).card = k)
    (i : Fin (3 * k)) (s : Option E) :
    ∃ F : Bool → Finset E,
      (∀ c, Connected (cable d) ((D i)ᶜ ∪ F c)) ∧
      (∀ c e, e ∈ F c → e ∈ D i ∧ some e ≠ s) ∧
      ∀ e, ¬(e ∈ F false ∧ e ∈ F true) := by
  let M := D i
  let available : E → Prop := fun e => e ∈ M ∧ some e ≠ s
  let capacity : E → ℕ := fun e => if available e then 1 else 0
  have hall : ∀ _ : Bool, Connected (cable d) univ := by
    intro c z hz u v
    by_contra huv
    have hcut := hc z ⟨u,v,huv⟩
    have hzero : (univ.filter fun e => z (cable d e).1 ≠ z (cable d e).2) = ∅ := by
      ext e
      simp [hz e (mem_univ e)]
    rw [hzero] at hcut
    simp at hcut
  have hcriterion : ∀ (P : Finset E) (h : Bool → B → B),
      (∀ c e, e ∈ Mᶜ ∨ e ∉ P → h c (cable d e).1 = h c (cable d e).2) →
      (∑ c, ((univ.image (h c)).card - 1)) ≤ ∑ e ∈ P, capacity e := by
    intro P h hflat
    let Q := P.filter available
    have hrank (c : Bool) :
        2 * ((univ.image (h c)).card - 1) ≤ Q.card := by
      by_cases hm : (univ.image (h c)).card ≤ 1
      · omega
      have hpart := partition_edges (cable d) (h c) 4 (fun _ => 0) (by
        intro a ha hother
        obtain ⟨v,_,hv⟩ := mem_image.mp ha
        let z : B → Bool := fun b => decide (h c b = a)
        have hn : PathSubtour.Nonconstant z := by
          obtain ⟨u,hu⟩ := hother
          refine ⟨v,u,?_⟩
          simp [z,hv,hu]
        have hout (e : E) (he : e ∉ M) : z (cable d e).1 = z (cable d e).2 := by
          have heq := hflat c e (.inl (mem_compl.mpr he))
          simp [z,heq]
        simpa [z] using
          complement_cut_four d hc D hD hcount i z hn hout) (lt_of_not_ge hm)
      have hcross :
          (univ.filter fun e => h c (cable d e).1 ≠ h c (cable d e).2).card ≤
            (Q ∪ s.toFinset).card := by
        apply card_le_card
        intro e he
        simp only [mem_filter, mem_univ, true_and] at he
        by_cases heM : e ∈ M
        · by_cases hes : some e = s
          · exact mem_union_right Q (by simp [hes])
          · apply mem_union_left
            have heP : e ∈ P := by
              by_contra hnP
              exact he (hflat c e (.inr hnP))
            exact mem_filter.mpr ⟨heP,⟨heM,hes⟩⟩
        · exact False.elim (he (hflat c e (.inl (mem_compl.mpr heM))))
      have hcard : (Q ∪ s.toFinset).card ≤ Q.card + 1 := by
        apply (card_union_le Q s.toFinset).trans
        cases s <;> simp
      simp only [sum_const_zero, add_zero] at hpart
      omega
    have hfalse := hrank false
    have htrue := hrank true
    calc
      ∑ c : Bool, ((univ.image (h c)).card - 1) =
          ((univ.image (h false)).card - 1) + ((univ.image (h true)).card - 1) := by
            rw [Fintype.sum_bool,add_comm]
      _ ≤ Q.card := by omega
      _ = ∑ e ∈ P, capacity e := by
        simp [Q,capacity,available,Finset.sum_ite_irrel]
  obtain ⟨F,hconn,hcap⟩ := (repair_counts_iff (g := fun _ : Bool => cable d)
    (S := fun _ => Mᶜ) (b := capacity) hall).mp hcriterion
  refine ⟨F,fun c => by simpa [M] using hconn c,?_,?_⟩
  · intro c e he
    have hpos : 1 ≤ copies F e := by
      rw [copies,Fintype.sum_bool]
      cases c <;> simp [he]
    have ha : available e := by
      by_contra hna
      have hce := hcap e
      have hzero : capacity e = 0 := if_neg hna
      rw [hzero] at hce
      omega
    exact ha
  · intro e he
    have htwo : 2 ≤ copies F e := by
      rw [copies,Fintype.sum_bool]
      simp [he.1,he.2]
    have hone : capacity e ≤ 1 := by
      by_cases ha : available e <;> simp [capacity,ha]
    have hce := hcap e
    exact (by omega : False)

/-- Each loopless cubic graph with edge connectivity three has a frame. -/
theorem frame_exists {B E : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E]
    (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d) (hc : ThreeCuts d)
    (s : Option E) : ∃ k, Nonempty (Frame d s k) := by
  have hthree := rotation_cut_three d hc
  have hfour := four_of_min_cut (rotation_three d) hthree (by decide)
  obtain ⟨k,hk,D,hD,hcount⟩ := exists_matching_cover (rotation d)
    (rotation_distinct d hd) hfour (rotation_three d)
  choose F hconn hsupp hdisj using fun i => matching_repairs d hc D hD hcount i s
  let index : Fin (3 * k) → B → Fin 3 := fun i b =>
    Classical.choose (unique_port d (hD i) b)
  have hindex (i : Fin (3 * k)) (b : B) (j : Fin 3) :
      (d (b,j)).1 ∈ D i ↔ j = index i b := by
    let hu := unique_port d (hD i) b
    constructor
    · intro hj
      exact (Classical.choose_spec hu).2 j hj
    · intro hj
      rw [hj]
      exact (Classical.choose_spec hu).1
  let selected (i : Fin (3 * k)) (b : B) : E := (d (b,index i b)).1
  let side (i : Fin (3 * k)) (b : B) : Bool := (d (b,index i b)).2
  let sign (i : Fin (3 * k)) (b : B) : Bool :=
    if some (selected i b) = s then side i b else decide (selected i b ∈ F i true)
  have hend (i : Fin (3 * k)) (p : E × Bool) (hp : p.1 ∈ D i) :
      d ((d.symm p).1,index i (d.symm p).1) = p := by
    have hport : (d ((d.symm p).1,(d.symm p).2)).1 ∈ D i := by
      simpa using hp
    have hj := (hindex i (d.symm p).1 (d.symm p).2).mp hport
    rw [← hj]
    exact d.apply_symm_apply p
  have hend_false (i : Fin (3 * k)) (e : E) (he : e ∈ D i) :
      d ((cable d e).1,index i (cable d e).1) = (e,false) := by
    simpa [cable] using hend i (e,false) he
  have hend_true (i : Fin (3 * k)) (e : E) (he : e ∈ D i) :
      d ((cable d e).2,index i (cable d e).2) = (e,true) := by
    simpa [cable] using hend i (e,true) he
  have hequal (i : Fin (3 * k)) (e : E) (he : e ∈ D i) :
      (sign i (cable d e).1 = sign i (cable d e).2 ↔ some e ≠ s) := by
    have hf := hend_false i e he
    have ht := hend_true i e he
    have hsf : selected i (cable d e).1 = e := congrArg Prod.fst hf
    have hst : selected i (cable d e).2 = e := congrArg Prod.fst ht
    have hbf : side i (cable d e).1 = false := congrArg Prod.snd hf
    have hbt : side i (cable d e).2 = true := congrArg Prod.snd ht
    by_cases hes : some e = s
    · simp [sign,hsf,hst,hbf,hbt,hes]
    · simp [sign,hsf,hst,hes]
  have hsign (i : Fin (3 * k)) (c : Bool) (e : E) (he : e ∈ F i c) :
      sign i (cable d e).1 = c := by
    have hdata := hsupp i c e he
    have hf := hend_false i e hdata.1
    have hsf : selected i (cable d e).1 = e := congrArg Prod.fst hf
    cases c
    · have hnot : e ∉ F i true := fun ht => hdisj i e ⟨he,ht⟩
      simp [sign,hsf,hdata.2,hnot]
    · simp [sign,hsf,hdata.2,he]
  have hjoin (i : Fin (3 * k)) (c : Bool) : Connected (cable d)
      ((D i)ᶜ ∪ ((D i).filter fun e => some e ≠ s ∧ sign i (cable d e).1 = c)) := by
    apply connected_mono (hconn i c)
    intro e he
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ he
    · apply mem_union_right
      have hdata := hsupp i c e he
      exact mem_filter.mpr ⟨hdata.1,hdata.2,hsign i c e he⟩
  exact ⟨k,⟨{
    pos := hk
    M := D
    sign := sign
    index := index
    unique := hindex
    count := hcount
    equal := hequal
    join := hjoin
  }⟩⟩

#print axioms frame_exists

end
end RailBridge.Branch
