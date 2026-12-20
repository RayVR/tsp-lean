import ComponentContraction
import ComponentBorders

/-!
# Mass limits for edge sets

Subtract the probability of no edges in `D ∪ M` from the probability of no edges in `D`.
The difference bounds the probability of an event that requires an edge of `M` and no edge of `D`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem mass_le {P Q : Finset E → Prop} (hw : ∀ X, 0 ≤ w X) (h : ∀ X, P X → Q X) :
    mass w P ≤ mass w Q := by
  classical
  rw [mass, mass]
  refine sum_le_sum fun X _ => ?_
  split_ifs with hP hQ
  · exact le_rfl
  · exact absurd (h X hP) hQ
  · exact hw X
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
private lemma mass_add_avoid_union_le {M : Finset E} {P : Finset E → Prop}
    (hw : ∀ X, 0 ≤ w X) (hp : ∀ X, P X → Disjoint X D ∧ ¬ Disjoint X M) :
    mass w P + mass w (fun X => Disjoint X (D ∪ M)) ≤ mass w (fun X => Disjoint X D) := by
  classical
  rw [mass, mass, mass, ← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  by_cases hP : P X <;> by_cases hDM : Disjoint X (D ∪ M)
  · exact absurd (disjoint_union_right.mp hDM).2 (hp X hP).2
  · simp [hP, hDM, (hp X hP).1]
  · simp [hP, hDM, (disjoint_union_right.mp hDM).1]
  · simp only [hP, hDM, ↓reduceIte, add_zero]
    split_ifs
    · exact hw X
    · exact le_rfl

theorem avoid_loss {M : Finset E} {l : ℕ} {P : Finset E → Prop} (hw : VoidLaw g w)
    (hd : ∀ e ∈ D, (g e).1 ≠ (g e).2) (hm : ∀ e ∈ M, (g e).1 ≠ (g e).2)
    (hc : (clusters g (univ \ D) univ).parts.card + M.card ≤
      (clusters g (univ \ (D ∪ M)) univ).parts.card + l)
    (hp : ∀ X, P X → Disjoint X D ∧ ¬ Disjoint X M) :
    mass w P ≤ (1 - 1 / (2:ℝ)^l) * mass w (fun X => Disjoint X D) := by
  have hsum : mass w P + mass w (fun X => Disjoint X (D ∪ M)) ≤
      mass w (fun X => Disjoint X D) :=
    mass_add_avoid_union_le hw.1 hp
  have hdm : ∀ e ∈ D ∪ M, (g e).1 ≠ (g e).2 := fun e he =>
    (mem_union.mp he).elim (hd e) (hm e)
  have hlow : (1 / (2 : ℝ) ^ l) * mass w (fun X => Disjoint X D) ≤
      mass w (fun X => Disjoint X (D ∪ M)) := by
    rw [hw.2.2 D hd, hw.2.2 (D ∪ M) hdm, div_mul_div_comm, one_mul, ← pow_add,
      div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by have := card_union_le D M; omega)
  rw [sub_mul, one_mul]
  linarith

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.mass_le
#print axioms RailBridge.Uniform.avoid_loss

/-!
# Parallel edges and pair cuts

With three or more parallel edges, the probability of no edge in the pair is at most one eighth.
This permits contraction. Thus a pair in a reduced graph has a cut of size eight or more.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] in
private lemma joins_of_pair_edge (hk : U.card = 2) {e : E}
    (heX : e ∈ X) (heD : e ∈ across g U A) :
    Joins g X U := by
  obtain ⟨h1, h2, hneA⟩ := mem_across.mp heD
  have hne : (g e).1 ≠ (g e).2 := fun h => hneA (by rw [h])
  have hpair : ({(g e).1, (g e).2} : Finset V) = U :=
    eq_of_subset_of_card_le (insert_subset h1 (singleton_subset_iff.mpr h2))
      (by rw [card_pair hne, hk])
  intro v hv u hu f hf
  have hfe : f (g e).1 = f (g e).2 :=
    hf e (mem_inter.mpr ⟨heX, mem_inside.mpr ⟨h1, h2⟩⟩)
  rw [← hpair, mem_insert, mem_singleton] at hv hu
  rcases hv with rfl | rfl <;> rcases hu with rfl | rfl <;> simp [hfe]

theorem parallel_cap (hw : VoidLaw g w) (hg : Wide g) (hr : Reduced g w)
    (hk : U.card = 2) (hn : A.Nonempty) (ha : A ⊂ U) :
    (across g U A).card ≤ 2 := by
  by_contra hle
  push_neg at hle
  set D := across g U A
  have hUne : U.Nonempty := hn.mono ha.1
  obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < D.card)
  have hJU : Joins g univ U := joins_of_pair_edge hk (mem_univ e₀) he₀
  have hred : ((U.card : ℝ) - 1) / 6 < excess g w U := hr U (by omega) hJU
  have hex : excess g w U ≤ mass w (fun X => Disjoint X D) := by
    unfold excess mass
    refine sum_le_sum fun X _ => ?_
    split_ifs with hdisj
    · have hle2 : (clusters g X U).parts.card ≤ 2 := hk ▸ (clusters g X U).card_parts_le_card
      have hreal : ((clusters g X U).parts.card : ℝ) - 1 ≤ 1 := by
        have : ((clusters g X U).parts.card : ℝ) ≤ 2 := by exact_mod_cast hle2
        linarith
      nlinarith [hw.1 X]
    · rw [not_disjoint_iff] at hdisj
      obtain ⟨e, heX, heD⟩ := hdisj
      have h1 : (clusters g X U).parts.card = 1 :=
        (joins_iff hUne).mp (joins_of_pair_edge hk heX heD)
      simp [h1]
  have hDoff : ∀ e ∈ D, (g e).1 ≠ (g e).2 := fun e he => border_off (mem_inter.mp he).2
  have hvoid : mass w (fun X => Disjoint X D) =
      (2 : ℝ) ^ (clusters g (univ \ D) univ).parts.card / (2 : ℝ) ^ (D.card + 1) :=
    hw.2.2 D hDoff
  have hcap : (clusters g (univ \ D) univ).parts.card ≤ max 1 (D.card / 3) := comp_cap hg D
  have hexp : (clusters g (univ \ D) univ).parts.card + 3 ≤ D.card + 1 := by omega
  have hpow : (2 : ℝ) ^ (clusters g (univ \ D) univ).parts.card * 8 ≤ (2 : ℝ) ^ (D.card + 1) := by
    calc
      (2 : ℝ) ^ (clusters g (univ \ D) univ).parts.card * 8
          = (2 : ℝ) ^ ((clusters g (univ \ D) univ).parts.card + 3) := by rw [pow_add]; norm_num
      _ ≤ (2 : ℝ) ^ (D.card + 1) := pow_le_pow_right₀ (by norm_num) hexp
  have hmass : mass w (fun X => Disjoint X D) ≤ 1 / 8 := by
    rw [hvoid, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hkR : (U.card : ℝ) = 2 := by exact_mod_cast hk
  linarith

theorem pair_width (hw : VoidLaw g w) (hg : Wide g) (hr : Reduced g w)
    (hk : U.card = 2) (hu : U ≠ univ) :
    8 ≤ (border g U).card := by
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < U.card)
  let A : Finset V := {v}
  have hn : A.Nonempty := singleton_nonempty v
  have ha : A ⊂ U := Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr hv, fun h => by simp [A, ← h] at hk⟩
  have hN : (across g U A).card ≤ 2 := parallel_cap hw hg hr hk hn ha
  have h1 := (hg A hn fun h => hu (eq_univ_of_forall fun x => ha.1 (by simp [h]))).1
  have h2 := (hg (U \ A) (sdiff_nonempty.mpr ha.2)
    fun h => hu (eq_univ_of_forall fun x => (mem_sdiff.mp (show x ∈ U \ A by rw [h]; simp)).1)).1
  rw [border_decomp ha.1] at h1
  rw [border_decomp (sdiff_subset : U \ A ⊆ U), across_flip, ports_compl ha.1] at h2
  omega

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.parallel_cap
#print axioms RailBridge.Uniform.pair_width

/-!
# The probability of a two-vertex component

A component of size two needs an active edge between its vertices.
At most two such edges are available. This gives a factor of three quarters.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

theorem local_avoid (hw : VoidLaw g w) (hg : Wide g) (hr : Reduced g w) :
    mass w (fun X => A ∈ (clusters g X U).parts) ≤
      (if A.card = 2 then (3:ℝ)/4 else 1) *
        (2 ^ (clusters g (univ \ across g U A) univ).parts.card /
          2 ^ ((across g U A).card + 1)) := by
  have hoff : ∀ e ∈ across g U A, (g e).1 ≠ (g e).2 := fun _ h =>
    border_off (mem_inter.mp h).2
  rw [← hw.2.2 _ hoff]
  split
  next hk =>
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
    have ha : {v} ⊂ A := ⟨singleton_subset_iff.mpr hv,
      fun h => by have hs := card_le_card h; rw [card_singleton] at hs; omega⟩
    have hcap := parallel_cap hw hg hr hk (singleton_nonempty v) ha
    let M := across g A {v}
    let D := across g U A
    have hc := clusters_mono (g := g) (U := univ)
      (show univ \ (D ∪ M) ⊆ univ \ D from sdiff_subset_sdiff Subset.rfl subset_union_left)
    have heq : (3:ℝ)/4 = 1 - 1/2^2 := by norm_num
    rw [heq]
    refine avoid_loss (M := M) hw hoff (fun _ h => border_off (mem_inter.mp h).2) ?_ ?_
    · change M.card ≤ 2 at hcap
      change (clusters g (univ \ D) univ).parts.card + M.card ≤
        (clusters g (univ \ (D ∪ M)) univ).parts.card + 2
      omega
    intro X hx
    obtain ⟨_,_,hj,hdis⟩ := mem_clusters.mp hx
    exact ⟨hdis, joins_iff_cut.mp hj _ (singleton_nonempty v) ha⟩
  · rw [one_mul]
    exact mass_le hw.1 (fun _ h => (mem_clusters.mp h).2.2.2)


end
end RailBridge.Uniform

/-!
# Internal cut gain

The deletion of the exterior edges separates the shore from the rest of the graph.
The deletion of an internal cut then increases the number of components.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private lemma part_ne_of_across (ha : A ⊆ U) {e : E} (he : e ∈ across g U A) :
    (clusters g (univ \ (border g U ∪ across g U A)) univ).part (g e).1 ≠
      (clusters g (univ \ (border g U ∪ across g U A)) univ).part (g e).2 := by
  intro heq
  have hmem : (g e).2 ∈ (clusters g (univ \ (border g U ∪ across g U A)) univ).part (g e).1 := by
    rw [heq]
    exact (clusters g (univ \ (border g U ∪ across g U A)) univ).mem_part (mem_univ _)
  have hrel := (mem_part.mp hmem).2.2
  have hf : decide ((g e).1 ∈ A) = decide ((g e).2 ∈ A) := by
    refine hrel (fun x => decide (x ∈ A)) fun x hx => ?_
    have hxY : x ∈ univ \ (border g U ∪ across g U A) := (mem_inter.mp hx).1
    have hnot : x ∉ border g U ∪ across g U A := (mem_sdiff.mp hxY).2
    have hnotB : x ∉ border g U := fun h => hnot (mem_union_left _ h)
    have hnotA : x ∉ across g U A := fun h => hnot (mem_union_right _ h)
    have hU : (g x).1 ∈ U ↔ (g x).2 ∈ U := not_not.mp (mt mem_border.mpr hnotB)
    have hiff : (g x).1 ∈ A ↔ (g x).2 ∈ A := by
      by_contra hne
      have h12 : (g x).1 ∈ U ∧ (g x).2 ∈ U := by
        by_cases h1 : (g x).1 ∈ A
        · exact ⟨ha h1, hU.mp (ha h1)⟩
        · have h2 : (g x).2 ∈ A := by
            by_contra h2
            exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
          exact ⟨hU.mpr (ha h2), ha h2⟩
      exact hnotA (mem_across.mpr ⟨h12.1, h12.2, hne⟩)
    simp [hiff]
  exact (mem_across.mp he).2.2 (by simpa using hf)

theorem internal_gain (hj : Joins g univ U) (hn : A.Nonempty) (ha : A ⊂ U) :
    (clusters g (univ \ border g U) univ).parts.card + 1 ≤
      (clusters g (univ \ (border g U ∪ across g U A)) univ).parts.card := by
  have hnd : ¬ Disjoint (univ : Finset E) (across g U A) :=
    joins_iff_cut.mp hj A hn ha
  obtain ⟨e, -, he⟩ := not_disjoint_iff.mp hnd
  have hsub : insert e (univ \ (border g U ∪ across g U A)) ⊆ univ \ border g U := by
    refine insert_subset ?_ ?_
    · refine mem_sdiff.mpr ⟨mem_univ e, ?_⟩
      intro hb
      obtain ⟨h1U, h2U, -⟩ := mem_across.mp he
      exact (mem_border.mp hb) ⟨fun _ => h2U, fun _ => h1U⟩
    · exact sdiff_subset_sdiff Subset.rfl subset_union_left
  have hle := clusters_mono (g := g) (U := univ) hsub
  have hlt := join_edge (g := g) (X := univ \ (border g U ∪ across g U A)) (U := univ)
    (mem_inside.mpr ⟨mem_univ _, mem_univ _⟩) (part_ne_of_across ha.subset he)
  exact Nat.succ_le_of_lt (lt_of_le_of_lt hle hlt)

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.internal_gain
