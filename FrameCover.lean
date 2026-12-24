import CubicFrame
import TriangleDistinct
import RationalSplitCover
import MatchedCutFour
import RepairLaw
import PartitionCharge
import CableStar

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

private theorem frame_data (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d)
    (hc : ThreeCuts d) (s : Option E) (head : Option B)
    (hhead : head.isSome = true → s = none) :
    ∃ k, ∃ G : Frame d s k, ∃ R : Fin (3 * k) → Bool → Finset E,
      (∀ i c, Connected (cable d) ((G.M i)ᶜ ∪ R i c)) ∧
      (∀ i c e, e ∈ R i c →
        e ∈ G.M i ∧ some e ≠ (match head with
          | none => s
          | some r => some ((d (r, G.index i r)).1))) ∧
      (∀ i c e, e ∈ R i c → G.sign i (cable d e).1 = c) ∧
      (∀ i, Matching (rotation d) (G.M i)) ∧
      ∀ i e, e ∈ G.M i →
        d ((cable d e).1, G.index i (cable d e).1) = (e, false) ∧
        d ((cable d e).2, G.index i (cable d e).2) = (e, true) := by
  have hthree := rotation_cut_three d hc
  have hfour := four_of_min_cut (rotation_three d) hthree (by decide)
  obtain ⟨k,hk,D,hD,hcount⟩ := exists_matching_cover (rotation d)
    (rotation_distinct d hd) hfour (rotation_three d)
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
  let effective (i : Fin (3 * k)) : Option E :=
    match head with
    | none => s
    | some r => some (selected i r)
  choose F hconn hsupp hdisj using fun i =>
    matching_repairs d hc D hD hcount i (effective i)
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
    have hne : some e ≠ s := by
      cases hh : head with
      | none =>
          simpa [effective, hh] using hdata.2
      | some r =>
          have hsnone : s = none := hhead (by simp [hh])
          simp [hsnone]
    cases c
    · have hnot : e ∉ F i true := fun ht => hdisj i e ⟨he,ht⟩
      simp [sign,hsf,hne,hnot]
    · simp [sign,hsf,hne,he]
  have hjoin (i : Fin (3 * k)) (c : Bool) : Connected (cable d)
      ((D i)ᶜ ∪ ((D i).filter fun e => some e ≠ s ∧ sign i (cable d e).1 = c)) := by
    apply connected_mono (hconn i c)
    intro e he
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ he
    · apply mem_union_right
      have hdata := hsupp i c e he
      have hne : some e ≠ s := by
        cases hh : head with
        | none =>
            simpa [effective, hh] using hdata.2
        | some r =>
            have hsnone : s = none := hhead (by simp [hh])
            simp [hsnone]
      exact mem_filter.mpr ⟨hdata.1,hne,hsign i c e he⟩
  let G : Frame d s k := {
    pos := hk
    M := D
    sign := sign
    index := index
    unique := hindex
    count := hcount
    equal := hequal
    join := hjoin
  }
  refine ⟨k,G,F,?_,?_,?_,?_,?_⟩
  · intro i c
    simpa [G] using hconn i c
  · intro i c e he
    have hdata := hsupp i c e he
    constructor
    · simpa [G] using hdata.1
    · change some e ≠ (match head with
        | none => s
        | some r => some (selected i r))
      intro heq
      apply hdata.2
      cases head <;> simpa [G,effective,selected] using heq
  · intro i c e he
    simpa [G] using hsign i c e he
  · intro i
    simpa [G] using hD i
  · intro i e he
    have heD : e ∈ D i := by simpa [G] using he
    exact ⟨by simpa [G] using hend_false i e heD,
      by simpa [G] using hend_true i e heD⟩

/-- Each loopless cubic graph with edge connectivity three has a frame. -/
theorem frame_exists {B E : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E]
    (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d) (hc : ThreeCuts d)
    (s : Option E) : ∃ k, Nonempty (Frame d s k) := by
  obtain ⟨k,G,_F,_hconn,_hsupp,_hsign,_hmatch,_hend⟩ :=
    frame_data d hd hc s none (by simp)
  exact ⟨k,⟨G⟩⟩

/-- A frame remains connected after deletion of one vertex. -/
theorem frame_away (d : B × Fin 3 ≃ E × Bool) (hd : Distinct d)
    (hc : ThreeCuts d) (r : B) :
    ∃ k, ∃ F : Frame d none k,
      ∀ (i : Fin (3 * k)) (c : Bool) (z : B → Bool),
        (∀ e, (e ∉ F.M i ∨ F.sign i (cable d e).1 = c) →
          (cable d e).1 ≠ r → (cable d e).2 ≠ r →
            z (cable d e).1 = z (cable d e).2) →
        ∀ u, u ≠ r → ∀ v, v ≠ r → z u = z v := by
  obtain ⟨k,G,R,hconn,hsupp,hsign,hmatch,hend⟩ :=
    frame_data d hd hc none (some r) (by simp)
  refine ⟨k,G,?_⟩
  intro i c z hz u hu v hv
  let rootEdge : E := (d (r,G.index i r)).1
  have hroot_unique (e : E) (he : e ∈ G.M i)
      (her : (cable d e).1 = r ∨ (cable d e).2 = r) : e = rootEdge := by
    rcases her with her | her
    · have hf := congrArg Prod.fst (hend i e he).1
      change (d ((cable d e).1,G.index i (cable d e).1)).1 = e at hf
      rw [her] at hf
      exact hf.symm
    · have ht := congrArg Prod.fst (hend i e he).2
      change (d ((cable d e).2,G.index i (cable d e).2)).1 = e at ht
      rw [her] at ht
      exact ht.symm
  have hrepair_away (e : E) (he : e ∈ R i c) :
      (cable d e).1 ≠ r ∧ (cable d e).2 ≠ r := by
    have hdata := hsupp i c e he
    constructor
    · intro her
      apply hdata.2
      simp only [Option.some.injEq]
      exact hroot_unique e hdata.1 (.inl her)
    · intro her
      apply hdata.2
      simp only [Option.some.injEq]
      exact hroot_unique e hdata.1 (.inr her)
  let S := univ.filter fun e => z (cable d e).1 ≠ z (cable d e).2
  let T := S.filter fun e => e ∉ G.M i
  have hTsub : T ⊆ (G.M i)ᶜ ∩ Paired.star (cable d) r := by
    intro e he
    have heT := mem_filter.mp he
    have heS := mem_filter.mp heT.1
    refine mem_inter.mpr ⟨mem_compl.mpr heT.2,?_⟩
    simp only [Paired.star,mem_filter,mem_univ,true_and]
    by_cases h₁ : (cable d e).1 = r
    · have h₂ : (cable d e).2 ≠ r := fun h => cable_ne hd e (h₁.trans h.symm)
      simp [h₁,h₂]
    · have h₂ : (cable d e).2 = r := by
        by_contra h₂
        exact heS.2 (hz e (by left; exact heT.2) h₁ h₂)
      simp [h₁,h₂]
  have hcompcard : ((G.M i)ᶜ ∩ Paired.star (cable d) r).card = 2 := by
    rw [cable_degree hd,Fin.sum_univ_three]
    let t := G.index i r
    have hmem (j : Fin 3) : (d (r,j)).1 ∈ G.M i ↔ j = t := G.unique i r j
    by_cases h₀ : t = 0
    · simp [hmem,h₀]
    by_cases h₁ : t = 1
    · simp [hmem,h₀,h₁]
    have h₂ : t = 2 := Fin.ext (by omega)
    simp [hmem,h₀,h₁,h₂]
  have hTle : T.card ≤ 2 := (card_le_card hTsub).trans_eq hcompcard
  let f : E × Bool → Bool := fun p => z (d.symm p).1
  have hfix (p : E × Bool) : f p = f (rotation d p) := by
    obtain ⟨⟨a,j⟩,rfl⟩ := d.surjective p
    simp [f]
  have hparity := matching_cut_parity (hmatch i) hfix
  have hST := filter_card_add_filter_neg_card_eq_card
    (s := S) (p := fun e => e ∈ G.M i)
  have hcast := congrArg (fun n : ℕ => (n : ZMod 2)) hST
  push_cast at hcast
  have hScable : univ.filter (fun e => f (e,false) ≠ f (e,true)) = S := by
    ext e
    simp [f,S,cable]
  rw [hScable] at hparity
  have hTeven : Even T.card := by
    apply even_iff_two_dvd.mpr
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp
    change (T.card : ZMod 2) = 0
    rw [hparity] at hcast
    simpa [T] using hcast
  by_cases hTzero : T.card = 0
  · apply hconn i c z
    · intro e he
      rcases mem_union.mp he with he | he
      · have heM := mem_compl.mp he
        by_cases h₁ : (cable d e).1 = r
        · apply Classical.byContradiction
          intro hne
          have heS : e ∈ S := mem_filter.mpr ⟨mem_univ _,hne⟩
          have heT : e ∈ T := mem_filter.mpr ⟨heS,heM⟩
          have hTempty := card_eq_zero.mp hTzero
          rw [hTempty] at heT
          exact not_mem_empty e heT
        · by_cases h₂ : (cable d e).2 = r
          · apply Classical.byContradiction
            intro hne
            have heS : e ∈ S := mem_filter.mpr ⟨mem_univ _,hne⟩
            have heT : e ∈ T := mem_filter.mpr ⟨heS,heM⟩
            have hTempty := card_eq_zero.mp hTzero
            rw [hTempty] at heT
            exact not_mem_empty e heT
          · exact hz e (by left; exact heM) h₁ h₂
      · have ha := hrepair_away e he
        exact hz e (by right; exact hsign i c e he) ha.1 ha.2
  · have hTcard : T.card = 2 := by
      obtain ⟨a,ha⟩ := hTeven
      omega
    have hTeq : T = (G.M i)ᶜ ∩ Paired.star (cable d) r := by
      apply eq_of_subset_of_card_le hTsub
      rw [hTcard,hcompcard]
    let z' : B → Bool := fun a => if a = r then !z a else z a
    have hz' : ∀ e ∈ (G.M i)ᶜ ∪ R i c,
        z' (cable d e).1 = z' (cable d e).2 := by
      intro e he
      rcases mem_union.mp he with he | he
      · have heM := mem_compl.mp he
        by_cases h₁ : (cable d e).1 = r
        · have h₂ : (cable d e).2 ≠ r := fun h => cable_ne hd e (h₁.trans h.symm)
          have heStar : e ∈ Paired.star (cable d) r := by
            simp [Paired.star,h₁,h₂]
          have heT : e ∈ T := hTeq.symm ▸ mem_inter.mpr ⟨he,heStar⟩
          have hne := (mem_filter.mp (mem_filter.mp heT).1).2
          dsimp [z']
          rw [if_pos h₁,if_neg h₂]
          cases hz₁ : z (cable d e).1 <;> cases hz₂ : z (cable d e).2 <;>
            simp [hz₁,hz₂] at hne ⊢
        · by_cases h₂ : (cable d e).2 = r
          · have heStar : e ∈ Paired.star (cable d) r := by
              simp [Paired.star,h₁,h₂]
            have heT : e ∈ T := hTeq.symm ▸ mem_inter.mpr ⟨he,heStar⟩
            have hne := (mem_filter.mp (mem_filter.mp heT).1).2
            dsimp [z']
            rw [if_neg h₁,if_pos h₂]
            cases hz₁ : z (cable d e).1 <;> cases hz₂ : z (cable d e).2 <;>
              simp [hz₁,hz₂] at hne ⊢
          · simpa [z',h₁,h₂] using hz e (by left; exact heM) h₁ h₂
      · have ha := hrepair_away e he
        simpa [z',ha.1,ha.2] using hz e
          (by right; exact hsign i c e he) ha.1 ha.2
    have huv := hconn i c z' hz' u v
    simpa [z',hu,hv] using huv

#print axioms frame_exists
#print axioms frame_away

end
end RailBridge.Branch
