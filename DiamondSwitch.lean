import StarFrequency

/-!
# Attachment and refinement bounds

The two ends of each edge of `X` are in one component of `Y`.
This property persists for each set of free edges.
The component count decreases if a new edge connects an isolated vertex.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

theorem refinement_cost {Y : Finset E}
    (hre : ∀ f : V → Bool, (∀ i ∈ Y, f (g i).1 = f (g i).2) →
      ∀ i ∈ X, f (g i).1 = f (g i).2) (D : Finset E) :
    (clusters g (Y ∪ D) univ).parts.card ≤ (clusters g (X ∪ D) univ).parts.card := by
  have hp : paths g (Y ∪ D) univ = paths g (X ∪ (Y ∪ D)) univ := by
    apply Setoid.ext
    intro u w
    constructor
    · intro h f hf
      exact h f fun e he => hf e (mem_inter.mpr
        ⟨mem_union_right X (mem_inter.mp he).1, (mem_inter.mp he).2⟩)
    · intro h f hf
      refine h f fun e he => ?_
      rcases mem_union.mp (mem_inter.mp he).1 with heX | heYD
      · refine hre f (fun i hi => hf i ?_) e heX
        exact mem_inter.mpr ⟨mem_union_left D hi, mem_inside.mpr ⟨mem_univ _, mem_univ _⟩⟩
      · exact hf e (mem_inter.mpr ⟨heYD, (mem_inter.mp he).2⟩)
  have hc : clusters g (Y ∪ D) univ = clusters g (X ∪ (Y ∪ D)) univ :=
    congrArg (fun s : Setoid V => by classical exact Finpartition.ofSetSetoid s (univ : Finset V)) hp
  rw [hc]
  exact clusters_mono (union_subset_union_right subset_union_right)

theorem attach_cost {Y : Finset E}
    (hre : ∀ f : V → Bool, (∀ i ∈ Y, f (g i).1 = f (g i).2) →
      ∀ i ∈ X, f (g i).1 = f (g i).2)
    (hi : Disjoint X (border g {v}))
    (ha : a ∈ Y) (hv : a ∈ border g {v}) (D : Finset E) :
    (clusters g (Y ∪ D) univ).parts.card + (if Disjoint D (border g {v}) then 1 else 0)
      ≤ (clusters g (X ∪ D) univ).parts.card := by
  by_cases hd : Disjoint D (border g {v})
  · simp only [if_pos hd]
    have hre' : ∀ f : V → Bool, (∀ i ∈ Y, f (g i).1 = f (g i).2) →
        ∀ i ∈ insert a X, f (g i).1 = f (g i).2 := by
      intro f hf i hi'
      rcases mem_insert.mp hi' with rfl | hiX
      · exact hf i ha
      · exact hre f hf i hiX
    have href : (clusters g (Y ∪ D) univ).parts.card ≤
        (clusters g (insert a (X ∪ D)) univ).parts.card := by
      simpa [insert_union] using refinement_cost hre' D
    have hne : (clusters g (X ∪ D) univ).part (g a).1 ≠
        (clusters g (X ∪ D) univ).part (g a).2 := by
      intro heq
      have hmem : (g a).2 ∈ (clusters g (X ∪ D) univ).part (g a).1 := by
        rw [heq]
        exact (clusters g (X ∪ D) univ).mem_part_self.mpr (mem_univ _)
      have hrel := (mem_part.mp hmem).2.2
      have hdisj : Disjoint (X ∪ D) (border g {v}) := disjoint_union_left.mpr ⟨hi, hd⟩
      have hfeq := hrel (fun u => decide (u = v)) fun e he => by
        have hnb : e ∉ border g {v} := disjoint_left.mp hdisj (mem_inter.mp he).1
        simp only [mem_border, mem_singleton, not_not] at hnb
        simp [hnb]
      simp only [decide_eq_decide] at hfeq
      exact (mem_border.mp hv) (by simpa using hfeq)
    have hlt := join_edge (X := X ∪ D) (U := univ) (e := a)
      (mem_inside.mpr ⟨mem_univ _, mem_univ _⟩) hne
    omega
  · simp only [if_neg hd, add_zero]
    exact refinement_cost hre D

end
end RailBridge.Uniform

/-!
# Support of binary cycles

Each set of edges with `cycleWeight` not equal to zero gives an `EvenState`.
If `univ` and `X` give an `EvenState`, the set `univ \ X` also gives an `EvenState`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

omit [Fintype V] [DecidableEq V] in
theorem weight_even (h : cycleWeight g X ≠ 0) : EvenState g X := by
  obtain ⟨x, hx⟩ : ((allCycles g).filter fun x => selected x = X).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    simp [cycleWeight, h0] at h
  obtain ⟨hxC, rfl⟩ := mem_filter.mp hx
  simp only [allCycles, mem_filter, mem_univ, true_and] at hxC
  intro f
  rw [selected, sum_filter]
  have hsum : ∑ e : E, (if x e ≠ 0 then f (g e).1 + f (g e).2 else 0) =
      ∑ e : E, x e * Binary.diff g f e := by
    refine sum_congr rfl fun e _ => ?_
    generalize x e = a
    fin_cases a <;> simp [Binary.diff, CharTwo.sub_eq_add]
  rw [hsum]
  exact hxC f

omit [Fintype V] [DecidableEq V] in
theorem even_rest (he : EvenState g univ) (hx : EvenState g X) :
    EvenState g (univ \ X) := by
  intro f
  have h := sum_sdiff (subset_univ X) (f := fun e => f (g e).1 + f (g e).2)
  rw [hx f, he f, add_zero] at h
  exact h

end
end RailBridge.Uniform

/-!
# Local triangle change

Replace edge `c` in `X` with edges `a` and `b` at vertex `v`.
The change preserves even degrees and all previous connections in each color.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

omit [Fintype V] [DecidableEq E] in
private lemma mem_border_single {p q : V} {i : E}
    (hi : g i = (p, q) ∨ g i = (q, p)) (hpq : p ≠ q) :
    i ∈ border g {p} := by
  rw [mem_border]
  rcases hi with h | h <;> simp [h, hpq, hpq.symm]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma mem_pair {p q : V} {i : E} (hi : g i = (p, q) ∨ g i = (q, p)) :
    (g i).1 = p ∨ (g i).2 = p := by
  rcases hi with h | h <;> simp [h]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma not_mem_pair {p r s : V} {i : E} (hi : g i = (r, s) ∨ g i = (s, r))
    (hr : p ≠ r) (hs : p ≠ s) : (g i).1 ≠ p ∧ (g i).2 ≠ p := by
  rcases hi with h | h <;> simp [h, hr.symm, hs.symm]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma ne_of_pair {p q r s : V} {i j : E}
    (hi : g i = (p, q) ∨ g i = (q, p)) (hj : g j = (r, s) ∨ g j = (s, r))
    (hr : p ≠ r) (hs : p ≠ s) : i ≠ j := by
  intro h
  have h1 := mem_pair hi
  have h2 := not_mem_pair hj hr hs
  rw [h] at h1
  exact h1.elim h2.1 h2.2

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma eq_of_pair {α : Type*} (f : V → α) {p q : V} {i : E}
    (hi : g i = (p, q) ∨ g i = (q, p)) (hf : f (g i).1 = f (g i).2) :
    f p = f q := by
  rcases hi with h | h <;> rw [h] at hf
  · exact hf
  · exact hf.symm

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma pair_eq_of {α : Type*} (f : V → α) {p q : V} {i : E}
    (hi : g i = (p, q) ∨ g i = (q, p)) (hpq : f p = f q) :
    f (g i).1 = f (g i).2 := by
  rcases hi with h | h <;> rw [h]
  · exact hpq
  · exact hpq.symm

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma pair_sum {α : Type*} [AddCommMonoid α] (f : V → α) {p q : V} {i : E}
    (hi : g i = (p, q) ∨ g i = (q, p)) :
    f (g i).1 + f (g i).2 = f p + f q := by
  rcases hi with h | h <;> simp [h, add_comm]

omit [Fintype V] in
theorem triangle_reroute {u z t : V} {c d e : E}
    (ha : g a = (v,u) ∨ g a = (u,v))
    (hb : g b = (v,z) ∨ g b = (z,v))
    (hc : g c = (u,z) ∨ g c = (z,u))
    (hd : g d = (v,t) ∨ g d = (t,v))
    (he : g e = (u,t) ∨ g e = (t,u))
    (hvu : v ≠ u) (hvz : v ≠ z) (hvt : v ≠ t)
    (huz : u ≠ z) (hut : u ≠ t) (hzt : z ≠ t)
    (h0 : Disjoint X (border g {v})) (h1 : c ∈ X) (h2 : e ∉ X) :
    let Y := insert a (insert b (X.erase c))
    a ∈ Y ∧ a ∈ border g {v} ∧
    (EvenState g X → EvenState g Y) ∧
    (∀ f : V → Bool, (∀ i ∈ Y, f (g i).1 = f (g i).2) →
      ∀ i ∈ X, f (g i).1 = f (g i).2) ∧
    (∀ f : V → Bool, (∀ i ∈ univ \ Y, f (g i).1 = f (g i).2) →
      ∀ i ∈ univ \ X, f (g i).1 = f (g i).2) := by
  intro Y
  have haB : a ∈ border g {v} := mem_border_single ha hvu
  have hbB : b ∈ border g {v} := mem_border_single hb hvz
  have hdB : d ∈ border g {v} := mem_border_single hd hvt
  have haX : a ∉ X := fun h => disjoint_left.mp h0 h haB
  have hbX : b ∉ X := fun h => disjoint_left.mp h0 h hbB
  have hdX : d ∉ X := fun h => disjoint_left.mp h0 h hdB
  have hab : a ≠ b := ne_of_pair ha.symm hb hvu.symm huz
  have hda : d ≠ a := ne_of_pair hd.symm ha hvt.symm hut.symm
  have hdb : d ≠ b := ne_of_pair hd.symm hb hvt.symm hzt.symm
  have hea : e ≠ a := ne_of_pair he.symm ha hvt.symm hut.symm
  have heb : e ≠ b := ne_of_pair he.symm hb hvt.symm hzt.symm
  have haY : a ∈ Y := mem_insert_self a _
  have hbY : b ∈ Y := mem_insert_of_mem (mem_insert_self b _)
  refine ⟨haY, haB, ?_, ?_, ?_⟩
  · intro hX f
    have ha' : a ∉ insert b (X.erase c) := by
      simp [hab, haX]
    have hb' : b ∉ X.erase c := fun h => hbX (mem_of_mem_erase h)
    dsimp only [Y]
    rw [sum_insert ha', sum_insert hb', sum_erase_eq_sub h1, hX f, zero_sub, CharTwo.neg_eq,
      pair_sum f ha, pair_sum f hb, pair_sum f hc]
    calc
      (f v + f u) + (f v + f z + (f u + f z))
          = (f v + f v) + (f u + f u) + (f z + f z) := by abel
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  · intro f hf i hiX
    by_cases hic : i = c
    · subst hic
      have hvu' : f v = f u := eq_of_pair f ha (hf a haY)
      have hvz' : f v = f z := eq_of_pair f hb (hf b hbY)
      exact pair_eq_of f hc (hvu'.symm.trans hvz')
    · exact hf i (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hic, hiX⟩)))
  · intro f hf i hi
    have hiX : i ∉ X := (mem_sdiff.mp hi).2
    by_cases hiY : i ∈ Y
    · have hcY : c ∈ univ \ Y := by
        refine mem_sdiff.mpr ⟨mem_univ c, ?_⟩
        simp only [Y, mem_insert, mem_erase, not_or, not_and]
        exact ⟨fun h => haX (h ▸ h1), fun h => hbX (h ▸ h1), fun h _ => h rfl⟩
      have hdY : d ∈ univ \ Y := by
        refine mem_sdiff.mpr ⟨mem_univ d, ?_⟩
        simp only [Y, mem_insert, mem_erase, not_or, not_and]
        exact ⟨hda, hdb, fun _ h => hdX h⟩
      have heY : e ∈ univ \ Y := by
        refine mem_sdiff.mpr ⟨mem_univ e, ?_⟩
        simp only [Y, mem_insert, mem_erase, not_or, not_and]
        exact ⟨hea, heb, fun _ h => h2 h⟩
      have hvt' : f v = f t := eq_of_pair f hd (hf d hdY)
      have hut' : f u = f t := eq_of_pair f he (hf e heY)
      have hvu' : f v = f u := hvt'.trans hut'.symm
      have huz' : f u = f z := eq_of_pair f hc (hf c hcY)
      simp only [Y, mem_insert, mem_erase] at hiY
      rcases hiY with rfl | rfl | ⟨_, hX⟩
      · exact pair_eq_of f ha hvu'
      · exact pair_eq_of f hb (hvu'.trans huz')
      · exact (hiX hX).elim
    · exact hf i (mem_sdiff.mpr ⟨mem_univ i, hiY⟩)

end
end RailBridge.Uniform

/-!
# A change that preserves connections in each color

The same change works for each set of free edges. It attaches the isolated vertex.
The path through the fourth vertex preserves the connections in the other color.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

theorem guarded_change (hEv : EvenState g univ)
    {u z t : V} {c d e : E}
    (ha : g a = (v,u) ∨ g a = (u,v))
    (hb : g b = (v,z) ∨ g b = (z,v))
    (hc : g c = (u,z) ∨ g c = (z,u))
    (hd : g d = (v,t) ∨ g d = (t,v))
    (he : g e = (u,t) ∨ g e = (t,u))
    (hvu : v ≠ u) (hvz : v ≠ z) (hvt : v ≠ t)
    (huz : u ≠ z) (hut : u ≠ t) (hzt : z ≠ t)
    (X : Finset E) (hx : EvenState g X) (ht : Fires g c e v X) :
    ∃ Y : Finset E, EvenState g Y ∧ (∀ i ∉ ({a,b,c} : Finset E), i ∈ X ↔ i ∈ Y) ∧
        ∀ D : Finset E, pairExcess g D Y +
          (if Disjoint D (border g {v}) then 1 else 0) ≤ pairExcess g D X := by
  have first (W : Finset E) (hw : EvenState g W) (h0 : Disjoint W (border g {v}))
      (h1 : c ∈ W) (h2 : e ∉ W) :
      ∃ Y : Finset E, EvenState g Y ∧ (∀ i ∉ ({a,b,c} : Finset E), i ∈ W ↔ i ∈ Y) ∧
        ∀ D : Finset E, pairExcess g D Y +
          (if Disjoint D (border g {v}) then 1 else 0) ≤ pairExcess g D W := by
    obtain ⟨hai, hab, heven, href, hother⟩ :=
      triangle_reroute ha hb hc hd he hvu hvz hvt huz hut hzt h0 h1 h2
    refine ⟨_, heven hw, ?_, ?_⟩
    · intro i hi
      simp only [mem_insert, mem_singleton, not_or] at hi
      simp [hi.1, hi.2.1, hi.2.2]
    · intro D
      have hcost := attach_cost href h0 hai hab D
      have hrest := refinement_cost hother D
      unfold pairExcess
      have hcR := (Nat.cast_le (α := ℝ)).mpr hcost
      have hrR := (Nat.cast_le (α := ℝ)).mpr hrest
      split_ifs at hcR ⊢ <;> push_cast at hcR <;> linarith only [hcR, hrR]
  rcases ht with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · exact first X hx h0 h1 h2
  obtain ⟨Y, hy, hsame, hcost⟩ := first (univ \ X) (even_rest hEv hx) h0
    (mem_sdiff.mpr ⟨mem_univ _,h1⟩) (fun h => (mem_sdiff.mp h).2 h2)
  refine ⟨univ \ Y, even_rest hEv hy, ?_, fun D => ?_⟩
  · intro i hi
    simpa using not_congr (hsame i hi)
  · rw [pairExcess_flip, ← pairExcess_flip g D X]
    exact hcost D

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.triangle_reroute
#print axioms RailBridge.Uniform.guarded_change
