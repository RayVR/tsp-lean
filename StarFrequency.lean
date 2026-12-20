import SingletonParity

/-!
# A local test for a change of colors

At the vertex, all edges have the same color. Edge `c` has the other color.
Edge `e` has the color of the edges at the vertex.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

def Fires (g : E → V × V) (c e : E) (v : V) (X : Finset E) : Prop :=
  (Disjoint X (border g {v}) ∧ c ∈ X ∧ e ∉ X) ∨
  (Disjoint (univ \ X) (border g {v}) ∧ c ∉ X ∧ e ∈ X)

def pairExcess (g : E → V × V) (D X : Finset E) : ℝ :=
  ((clusters g (X ∪ D) univ).parts.card : ℝ) - 1 +
  (((clusters g ((univ \ X) ∪ D) univ).parts.card : ℝ) - 1)

theorem pairExcess_flip (g : E → V × V) (D X : Finset E) :
    pairExcess g D (univ \ X) = pairExcess g D X := by
  rw [pairExcess, pairExcess, show univ \ (univ \ X) = X by ext; simp, add_comm]

omit [Fintype V] in
theorem fires_stable {c e : E} {Y : Finset E}
    (h : ∀ i ∈ insert e (insert c (border g {v})), i ∈ X ↔ i ∈ Y) :
    Fires g c e v X ↔ Fires g c e v Y := by
  have h1 : ∀ i ∈ border g {v}, i ∈ X ↔ i ∈ Y :=
    fun i hi => h i (by simp [hi])
  have h2 : Disjoint X (border g {v}) ↔ Disjoint Y (border g {v}) := by
    simp only [disjoint_right]
    exact forall_congr' fun i => forall_congr' fun hi => not_congr (h1 i hi)
  have h3 : Disjoint (univ \ X) (border g {v}) ↔ Disjoint (univ \ Y) (border g {v}) := by
    simp only [disjoint_right, mem_sdiff, mem_univ, true_and, not_not]
    exact forall_congr' fun i => forall_congr' fun hi => h1 i hi
  rw [Fires, Fires, h2, h3, h c (by simp), h e (by simp)]

omit [Fintype V] in
theorem fires_exclusive {u : V} {c d e f : E}
    (hb : ¬ Disjoint (border g {v}) (border g {u}))
    (hc : c ∈ border g {u}) (hv : Fires g c e v X) (hu : Fires g d f u X) : False := by
  obtain ⟨i, hi, hj⟩ := not_disjoint_iff.mp hb
  have hs {A : Finset E} (h : Disjoint (univ \ X) A) {z : E} (hz : z ∈ A) : z ∈ X := by
    by_contra hx
    exact disjoint_right.mp h hz (mem_sdiff.mpr ⟨mem_univ _, hx⟩)
  rcases hv with ⟨h, h', _⟩ | ⟨h, h', _⟩ <;> rcases hu with ⟨k, _⟩ | ⟨k, _⟩
  · exact disjoint_right.mp k hc h'
  · exact disjoint_right.mp h hi (hs k hj)
  · exact disjoint_right.mp k hj (hs h hi)
  · exact h' (hs k hc)

end
end RailBridge.Uniform

/-!
# Star deletion

Remove the four edges of one vertex and a maximum of two other edges.
That vertex is one component.
The other vertices are one connected component.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

private lemma star_joins (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card)
    (hn : 4 ≤ Fintype.card V) (v : V) (D : Finset E)
    (hD : D.card ≤ 2) :
    Joins g (univ \ (border g {v} ∪ D)) (univ \ {v}) := by
  let U : Finset V := univ \ {v}
  rw [joins_iff_cut]
  intro A hAne hAU hdisj
  let B : Finset V := U \ A
  have hAsub : A ⊆ U := hAU.subset
  have hBsub : B ⊆ U := sdiff_subset
  have hBne : B.Nonempty := sdiff_nonempty.mpr hAU.2
  have hUcard : 3 ≤ U.card := by
    rw [card_sdiff (subset_univ _), card_univ, card_singleton]
    omega
  have hBcard : B.card = U.card - A.card := card_sdiff hAsub
  have hAleU : A.card ≤ U.card := card_le_card hAsub
  have hApos : 1 ≤ A.card := hAne.card_pos
  have hBpos : 1 ≤ B.card := hBne.card_pos
  have hcut : ∀ S : Finset V, S ⊆ U → S.Nonempty → (U \ S).Nonempty →
      (if S.card = 1 then 4 else 6) ≤ (border g S).card := by
    intro S hSsub hSne hScne
    by_cases h1 : S.card = 1
    · obtain ⟨u, rfl⟩ := card_eq_one.mp h1
      simp [h4 u]
    · rw [if_neg h1]
      have hS2 : 2 ≤ S.card := by
        have := hSne.card_pos
        omega
      obtain ⟨u, hu⟩ := hScne
      obtain ⟨huU, huS⟩ := mem_sdiff.mp hu
      have huv : u ≠ v := fun h => (mem_sdiff.mp huU).2 (mem_singleton.mpr h)
      have hvS : v ∉ S := fun h => (mem_sdiff.mp (hSsub h)).2 (mem_singleton_self v)
      have hSc2 : 2 ≤ (univ \ S).card :=
        one_lt_card.mpr ⟨u, mem_sdiff.mpr ⟨mem_univ u, huS⟩,
          v, mem_sdiff.mpr ⟨mem_univ v, hvS⟩, huv⟩
      exact h6 S hS2 hSc2
  have hcutA := hcut A hAsub hAne hBne
  have hUBne : (U \ B).Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    exact ⟨a, mem_sdiff.mpr ⟨hAsub ha, fun h => (mem_sdiff.mp h).2 ha⟩⟩
  have hcutB := hcut B hBsub hBne hUBne
  have hsum : 10 ≤ (border g A).card + (border g B).card := by
    split_ifs at hcutA hcutB <;> omega
  have hdecA := border_decomp (g := g) hAsub
  have hdecB := border_decomp (g := g) hBsub
  rw [across_flip, ports_compl hAsub] at hdecB
  have hUborder : (border g U).card = 4 := by
    rw [compl_border, h4 v]
  have hle : (border g U ∩ border g A).card ≤ (border g U).card :=
    card_le_card inter_subset_left
  have hacross : 3 ≤ (across g U A).card := by omega
  have hsubD : across g U A ⊆ D := by
    intro e he
    by_contra heD
    obtain ⟨h1, h2, _⟩ := mem_across.mp he
    have hnotB : e ∉ border g {v} := fun hbv =>
      mem_border.mp hbv (iff_of_false (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).2)
    exact disjoint_right.mp hdisj he
      (mem_sdiff.mpr ⟨mem_univ e, fun h => (mem_union.mp h).elim hnotB heD⟩)
  have hcardD := card_le_card hsubD
  omega

theorem star_deletion (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card)
    (hn : 4 ≤ Fintype.card V) (v : V) (D : Finset E)
    (hD : D.card ≤ 2) :
    (clusters g (univ \ (border g {v} ∪ D)) univ).parts.card = 2 := by
  let X : Finset E := univ \ (border g {v} ∪ D)
  let U : Finset V := univ \ {v}
  let P := clusters g X univ
  have hdisj_v : Disjoint X (border g {v}) :=
    disjoint_left.mpr fun e heX heB => (mem_sdiff.mp heX).2 (mem_union_left D heB)
  have hv_mem : {v} ∈ P.parts := by
    refine mem_clusters.mpr ⟨singleton_nonempty v, subset_univ _, ?_, ?_⟩
    · intro x hx y hy
      rw [mem_singleton.mp hx, mem_singleton.mp hy]
    · rwa [across_full]
  have hU_ne : U.Nonempty := by
    refine card_pos.mp ?_
    rw [card_sdiff (subset_univ _), card_univ, card_singleton]
    omega
  have hU_mem : U ∈ P.parts := by
    refine mem_clusters.mpr ⟨hU_ne, subset_univ _, star_joins h4 h6 hn v D hD, ?_⟩
    rwa [across_full, compl_border]
  have hparts : P.parts = {{v}, U} := by
    ext C
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hC
      obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hC
      by_cases huv : u = v
      · exact Or.inl (P.eq_of_mem_parts hC hv_mem hu (mem_singleton.mpr huv))
      · exact Or.inr (P.eq_of_mem_parts hC hU_mem hu
          (mem_sdiff.mpr ⟨mem_univ u, fun h => huv (mem_singleton.mp h)⟩))
    · rintro (rfl | rfl)
      · exact hv_mem
      · exact hU_mem
  have hne : ({v} : Finset V) ≠ U := fun h => by
    have hvU : v ∈ U := h ▸ mem_singleton_self v
    exact (mem_sdiff.mp hvU).2 (mem_singleton_self v)
  change P.parts.card = 2
  rw [hparts, card_pair hne]

end
end RailBridge.Uniform

/-!
# Star frequency

A vertex has no selected edge with mass one eighth.
The local switch event has mass one sixteenth.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v : V} {a b : E}

omit [DecidableEq E] in
private lemma mass_or (w : Finset E → ℝ) {P Q : Finset E → Prop}
    (hd : ∀ X, ¬ (P X ∧ Q X)) :
    mass w (fun X => P X ∨ Q X) = mass w P + mass w Q := by
  classical
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  by_cases hp : P X <;> by_cases hq : Q X
  · exact (hd X ⟨hp, hq⟩).elim
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]

omit [Fintype V] [DecidableEq V] in
private lemma mass_compl (hEv : EvenState g univ) (P : Finset E → Prop) :
    mass (cycleWeight g) (fun X => P (univ \ X)) = mass (cycleWeight g) P := by
  classical
  have hm : ∀ Q : Finset E → Prop,
      mass (cycleWeight g) Q =
        ∑ X : Finset E, cycleWeight g X * (if Q X then (1 : ℝ) else 0) := by
    intro Q
    unfold mass
    refine sum_congr rfl fun X _ => ?_
    by_cases h : Q X <;> simp [h]
  rw [hm, hm]
  exact opposite_mass hEv (fun X => if P X then (1 : ℝ) else 0)

private lemma star_union_mass [Nonempty V] (hj : Joins g univ univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card) (hn : 4 ≤ Fintype.card V)
    (v : V) (D : Finset E) (hD : D.card ≤ 2)
    (hdisj : Disjoint (border g {v}) D)
    (hnl : ∀ i ∈ D, (g i).1 ≠ (g i).2) :
    mass (cycleWeight g) (fun X => Disjoint X (border g {v} ∪ D)) =
      2 ^ 2 / 2 ^ (5 + D.card) := by
  have hnl' : ∀ i ∈ border g {v} ∪ D, (g i).1 ≠ (g i).2 := by
    intro i hi
    rcases mem_union.mp hi with hb | hd
    · exact fun h => mem_border.mp hb (by rw [h])
    · exact hnl i hd
  rw [(cycle_law hj).2.2 (border g {v} ∪ D) hnl',
    star_deletion h4 h6 hn v D hD, card_union_of_disjoint hdisj, h4 v]
  ring_nf

lemma star_mass [Nonempty V] (hj : Joins g univ univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card) (hn : 4 ≤ Fintype.card V) (v : V) :
    mass (cycleWeight g) (fun X => Disjoint X (border g {v})) = 1 / 8 := by
  have h := star_union_mass hj h4 h6 hn v ∅ (by simp) (by simp) (by simp)
  simpa [union_empty] using h.trans (by norm_num)

theorem fires_mass [Nonempty V] (hj : Joins g univ univ)
    (hEv : EvenState g univ)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card) (hn : 4 ≤ Fintype.card V)
    {u z t : V} {c e : E}
    (hc : g c = (u,z) ∨ g c = (z,u))
    (he : g e = (u,t) ∨ g e = (t,u))
    (hvu : v ≠ u) (hvz : v ≠ z) (hvt : v ≠ t)
    (huz : u ≠ z) (hut : u ≠ t) (hzt : z ≠ t) :
    mass (cycleWeight g) (Fires g c e v) = 1 / 16 := by
  have hcnl : (g c).1 ≠ (g c).2 := by
    rcases hc with h | h <;> simp [h, huz, huz.symm]
  have henl : (g e).1 ≠ (g e).2 := by
    rcases he with h | h <;> simp [h, hut, hut.symm]
  have hce : c ≠ e := by
    intro h
    rw [h] at hc
    rcases hc with hc | hc <;> rcases he with he | he <;>
      have h' := hc.symm.trans he <;> simp only [Prod.mk.injEq] at h'
    · exact hzt h'.2
    · exact hut h'.1
    · exact huz h'.1.symm
    · exact hzt h'.1
  have hcB : c ∉ border g {v} := by
    rcases hc with h | h <;> simp [h, hvu.symm, hvz.symm]
  have heB : e ∉ border g {v} := by
    rcases he with h | h <;> simp [h, hvu.symm, hvt.symm]
  have h1 : mass (cycleWeight g) (fun X => Disjoint X (border g {v} ∪ {e})) = 1 / 16 := by
    have h := star_union_mass hj h4 h6 hn v {e} (by simp)
      (disjoint_singleton_right.mpr heB) (by simpa using henl)
    simpa using h.trans (by norm_num)
  have h2 : mass (cycleWeight g) (fun X => Disjoint X (border g {v} ∪ {e, c})) = 1 / 32 := by
    have hcard : ({e, c} : Finset E).card = 2 := card_pair hce.symm
    have h := star_union_mass hj h4 h6 hn v {e, c} (by omega)
      (disjoint_insert_right.mpr ⟨heB, disjoint_singleton_right.mpr hcB⟩)
      (by intro i hi; rcases mem_insert.mp hi with rfl | hi
          · exact henl
          · rw [mem_singleton.mp hi]; exact hcnl)
    rw [hcard] at h
    exact h.trans (by norm_num)
  let P₁ : Finset E → Prop := fun X => Disjoint X (border g {v}) ∧ c ∈ X ∧ e ∉ X
  let P₂ : Finset E → Prop := fun X => Disjoint (univ \ X) (border g {v}) ∧ c ∉ X ∧ e ∈ X
  have hsplit : (fun X => Disjoint X (border g {v} ∪ {e})) =
      (fun X => Disjoint X (border g {v} ∪ {e, c}) ∨ P₁ X) := by
    funext X
    apply propext
    simp only [P₁, disjoint_union_right, disjoint_singleton_right,
      disjoint_insert_right]
    by_cases hcX : c ∈ X <;> tauto
  have hdisj1 : ∀ X, ¬ (Disjoint X (border g {v} ∪ {e, c}) ∧ P₁ X) := by
    intro X ⟨hA, _, hcX, _⟩
    exact disjoint_left.mp hA hcX (by simp)
  have hP₁ : mass (cycleWeight g) P₁ = 1 / 32 := by
    rw [hsplit, mass_or _ hdisj1] at h1
    linarith
  have hP₂_eq : P₂ = fun X => P₁ (univ \ X) := by
    funext X
    simp [P₁, P₂]
  have hP₂ : mass (cycleWeight g) P₂ = 1 / 32 := by
    rw [hP₂_eq, mass_compl hEv P₁, hP₁]
  have hF : Fires g c e v = fun X => P₁ X ∨ P₂ X := rfl
  have hdisj2 : ∀ X, ¬ (P₁ X ∧ P₂ X) := fun X ⟨⟨_, hcX, _⟩, ⟨_, hncX, _⟩⟩ => hncX hcX
  rw [hF, mass_or _ hdisj2, hP₁, hP₂]
  norm_num

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.star_deletion
#print axioms RailBridge.Uniform.star_mass
#print axioms RailBridge.Uniform.fires_mass
