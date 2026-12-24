import TraceFee
import LevelPrices
import UniformRank.Moments

/-!
# Repairs after deletion of a vertex of degree six

A six-edge-connected graph gives three shared connections after root deletion.
The uniform parity law then bounds the mean repair cost.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Nontrivial B]
    [Fintype E] [DecidableEq E] {g : E → B × B}

omit [Nontrivial B] [DecidableEq E] in
private theorem parity_of_binary_flow {z : E → ZMod 2} (hz : Binary.Flow g z) :
    Parity g (fun e => decide (z e = 1)) := by
  intro v
  rw [even_iff_two_dvd, ← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_sum]
  calc
    (∑ e ∈ star g v, ((decide (z e = 1)).toNat : ZMod 2)) =
        ∑ e ∈ star g v, z e := by
      refine sum_congr rfl fun e _ => ?_
      generalize z e = a
      exact (show ∀ a : ZMod 2, ((decide (a = 1)).toNat : ZMod 2) = a by decide) a
    _ = 0 := by
      rw [← Binary.star_value]
      exact hz _

omit [Nontrivial B] in
private theorem six_pair_sum_zero
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f)
    {e d : E} (hed : e ≠ d) :
    ∑ x : EvenColors g, shade (x.val e) * shade (x.val d) = 0 := by
  have h4 : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f :=
    fun f hf => (by omega : 4 ≤ 6).trans (hc f hf)
  obtain ⟨z,hz,he,hd,_⟩ := incidence_flow h4 hed
  let q : E → Bool := fun a => decide (z a = 1)
  have hq : Parity g q := parity_of_binary_flow hz
  have hs := EvenColors.sum_change q hq
    (fun x => shade (x e) * shade (x d))
  have hflip (x : EvenColors g) :
      shade (x.val e ^^ q e) * shade (x.val d ^^ q d) =
        -(shade (x.val e) * shade (x.val d)) := by
    rw [shade_xor, shade_xor]
    have hqe : q e = true := by simp [q,he]
    have hqd : q d = false := by simp [q,hd]
    rw [hqe,hqd]
    cases x.val e <;> cases x.val d <;> norm_num [shade]
  rw [sum_congr rfl fun x _ => hflip x, sum_neg_distrib] at hs
  linarith

private theorem interior_triple_density
    {V : Type} [Fintype V] [DecidableEq V]
    {G : E → Option V × Option V}
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary G f)
    (hr : (star G none).card = 6) (o : V) :
    Connected (interior G o) univ ∧ TripleDensity (interior G o) ∅ := by
  let a := interior G o
  have hdense : TripleDensity a ∅ := by
    intro f _
    by_cases hm : (univ.image f).card ≤ 1
    · simp [Nat.sub_eq_zero_of_le hm]
    let F := Option.map f
    let P := univ.filter fun e => f (a e).1 ≠ f (a e).2
    have hset : univ.image F = insert none ((univ.image f).image some) := by
      ext i
      simp only [mem_insert, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_|v,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨_,⟨v,rfl⟩,rfl⟩
      · rintro (rfl|⟨_,⟨v,rfl⟩,rfl⟩)
        · exact ⟨none,rfl⟩
        · exact ⟨some v,rfl⟩
    have hcard : (univ.image F).card = (univ.image f).card + 1 := by
      rw [hset, card_insert_of_not_mem (by simp),
        card_image_of_injective _ (Option.some_injective V)]
    have hsize : 1 < (univ.image F).card := by omega
    have he := count_crossing_edges hc (P ∪ star G none) F (by
      intro e h
      rw [mem_union, not_or] at h
      have hu : f (a e).1 = f (a e).2 := by
        exact Classical.byContradiction fun hn => h.1 (mem_filter.mpr ⟨mem_univ _,hn⟩)
      have hv := h.2
      rcases hde : G e with ⟨_|i,_|j⟩ <;>
        simp [a, F, interior, star, hde] at hu hv ⊢
      exact hu) hsize
    have hk := card_union_le P (star G none)
    rw [hr] at hk
    have hP : P.card =
        (univ.filter fun d => f (a d).1 ≠ f (a d).2).card := rfl
    change 3 * ((univ.image f).card - 1) ≤ P.card
    omega
  refine ⟨?_,hdense⟩
  intro z hz u v
  by_contra hcolor
  have huv : u ≠ v := fun h => hcolor (congrArg z h)
  let f : V → V := fun i => if z i = z u then u else v
  have hf : ∀ e, f (a e).1 = f (a e).2 := by
    intro e
    have heq : z (a e).1 = z (a e).2 := by simpa [a] using hz e (mem_univ _)
    simp [f,heq]
  have hu : u ∈ univ.image f := mem_image.mpr ⟨u,mem_univ _,by simp [f]⟩
  have hv : v ∈ univ.image f :=
    mem_image.mpr ⟨v,mem_univ _,by simp [f,Ne.symm hcolor]⟩
  have hsub : {u,v} ⊆ univ.image f := insert_subset hu (singleton_subset_iff.mpr hv)
  have htwo : 2 ≤ (univ.image f).card := by
    rw [← card_pair huv]
    exact card_le_card hsub
  have hh := hdense f (by simp)
  have hzero : (univ.filter fun e => f (a e).1 ≠ f (a e).2) = ∅ := by
    ext e
    simp [hf e]
  rw [hzero, card_empty] at hh
  omega

omit [Nontrivial B] [Fintype E] [DecidableEq E] in
private theorem interior_away
    (r : B) (o : ↥(univ.erase r)) {Y : Finset E}
    (h : Connected (interior (sideGraph g (univ.erase r)) o) Y) : Away g r Y := by
  let S := univ.erase r
  let G := sideGraph g S
  have ha : Away G none Y := away_of_interior h
  intro f hf u v hu hv
  let z : Option S → Bool := Option.elim' false (fun x => f x.val)
  have hz : ∀ e ∈ Y, (G e).1 ≠ none → (G e).2 ≠ none →
      z (G e).1 = z (G e).2 := by
    intro e he h₁ h₂
    by_cases hleft : (g e).1 ∈ S
    · by_cases hright : (g e).2 ∈ S
      · change z (sideVertex S (g e).1) = z (sideVertex S (g e).2)
        simp [z, sideVertex, hleft, hright]
        exact hf e he (mem_erase.mp hleft).1 (mem_erase.mp hright).1
      · exact (h₂ (side_none S hright)).elim
    · exact (h₁ (side_none S hleft)).elim
  exact ha z hz (some ⟨u,by simp [S,hu]⟩) (some ⟨v,by simp [S,hv]⟩)
    (by simp) (by simp)

/-- Uniform parity states have a common repair with the six-edge cost bound. -/
theorem six_repair
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f)
    (r : B) (hd : (star g r).card = 6) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hz : ∀ e ∈ star g r, w e = 0) :
    ∃ H : EvenColors g → Finset E,
      (∀ x c, Away g r (color x.val c ∪ H x)) ∧
      9 * (∑ x, ∑ e ∈ H x, w e) ≤
        (Fintype.card (EvenColors g) : ℝ) * ∑ e, w e := by
  let S : Finset B := univ.erase r
  obtain ⟨o,ho⟩ : ∃ o : B, o ≠ r := exists_ne r
  let root : S := ⟨o,by simp [S,ho]⟩
  let G := sideGraph g S
  let a := interior G root
  have hsurj : Function.Surjective (sideVertex S) := by
    rintro (_|v)
    · exact ⟨r,by simp [sideVertex,S]⟩
    · exact ⟨v.val,side_some S v⟩
  have hcuts : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary G f := by
    intro f hf
    obtain ⟨u,v,huv⟩ := hf
    obtain ⟨u',rfl⟩ := hsurj u
    obtain ⟨v',rfl⟩ := hsurj v
    simpa [G, sideGraph, Function.comp_def] using
      hc (f ∘ sideVertex S) ⟨u',v',huv⟩
  have hroot : (star G none).card = 6 := by
    have heq : star G none = star g r := by
      rw [root_star]
      ext e
      simp [S,star]
    rw [heq,hd]
  letI : Nonempty S := ⟨root⟩
  obtain ⟨hall,hdense⟩ := interior_triple_density hcuts hroot root
  have hdense' : TripleDensity a (star g r) := fun f _ => hdense f (by simp)
  obtain ⟨F,hF,_,hcopies⟩ := three_connections hall hdense'
  have hcount (e : E) : (univ.filter fun j => e ∈ F j).card ≤ 1 := by
    rw [card_filter]
    exact hcopies e
  have htrace := trace_fee (p := fun _ : EvenColors g => 1)
    (x := fun x : EvenColors g => x.val) (S := star g r) hall root hw
    (by decide : 1 < 3) hF hcount hz (c := 0) le_rfl zero_le_one
    (fun _ => zero_le_one) (by
      intro e d hed _ _
      simp [six_pair_sum_zero hc hed])
  have hbase : 3 * fee a w ∅ ≤ ∑ e, w e := by
    simpa [a] using shared_minimum hall hw (S := star g r) hz hF hcopies
  choose R hR hRcost using fun x : EvenColors g => fun c : Bool =>
    fee_attained (w := w) (X := color x.val c) hall
  let H : EvenColors g → Finset E := fun x => R x false ∪ R x true
  have hconn (x : EvenColors g) (c : Bool) : Connected a (color x.val c ∪ H x) := by
    cases c
    · exact connected_mono (hR x false)
        (union_subset_union (Subset.refl _) subset_union_left)
    · exact connected_mono (hR x true)
        (union_subset_union (Subset.refl _) subset_union_right)
  have hcost (x : EvenColors g) :
      (∑ e ∈ H x, w e) ≤
        fee a w (color x.val false) + fee a w (color x.val true) := by
    calc
      (∑ e ∈ H x, w e) ≤ (∑ e ∈ R x false, w e) + ∑ e ∈ R x true, w e := by
        have hu := sum_union_inter (s₁ := R x false) (s₂ := R x true) (f := w)
        have hi : 0 ≤ ∑ e ∈ R x false ∩ R x true, w e :=
          sum_nonneg fun e _ => hw e
        dsimp only [H]
        linarith
      _ = _ := by rw [← hRcost x false, ← hRcost x true]
  refine ⟨H,?_,?_⟩
  · intro x c
    exact interior_away r root (hconn x c)
  have hsum : (∑ x : EvenColors g, ∑ e ∈ H x, w e) ≤
      ∑ x : EvenColors g,
        (fee a w (color x.val false) + fee a w (color x.val true)) := by
    exact sum_le_sum fun x _ => hcost x
  have hN : 0 ≤ (Fintype.card (EvenColors g) : ℝ) := by positivity
  have hmul := mul_nonneg hN (sub_nonneg.mpr hbase)
  norm_num at htrace
  have htrace' :
      (∑ x : EvenColors g,
        (fee a w (color x.val false) + fee a w (color x.val true))) ≤
          (Fintype.card (EvenColors g) : ℝ) * (1 / 3) * fee a w ∅ := by
    simpa [a,add_comm] using htrace
  nlinarith [hsum,htrace',hmul]

#print axioms six_repair
end
end RailBridge.Paired
