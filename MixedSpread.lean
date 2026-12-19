import CycleBall
import GraphBoundary
import Mathlib.Data.Fintype.Prod

/-!
# Six mixed sites in port graphs

Each active site has two or more active neighbors.
The girth bound gives six or more active sites.
If five or fewer sites have both colors, one active site has all ports of one color.
The ball bound gives three or more full sites for that color.
If that color has three full sites, two nonadjacent full sites give a four-cycle.
Thus each color has four or more full sites, and the separator bound gives six mixed sites.
-/

namespace CyclePorts

open Finset RailBridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (site : E × Bool → V)

/-- The opposite site of a port. -/
def nearPort (j : E × Bool) : V := site (j.1,!j.2)

/-- The sites adjacent to a vertex. -/
def nearSite (v : V) : Finset V :=
  (univ.filter fun j => site j = v).image (nearPort site)

omit [Fintype V] [DecidableEq E] in
private theorem nearSite_symm (v w : V) : w ∈ nearSite site v ↔ v ∈ nearSite site w := by
  suffices h : ∀ u z, z ∈ nearSite site u → u ∈ nearSite site z from ⟨h v w, h w v⟩
  intro u z hz
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨(j.1, !j.2), mem_filter.mpr ⟨mem_univ _, rfl⟩, ?_⟩
  simpa [nearPort] using (mem_filter.mp hj).2

/-- Every admissible two-color partition of the edges splits six or more sites. -/
theorem mixed_spread
    (hdeg : ∀ v, 4 ≤ (nearSite site v).card)
    (hi : ∀ p q, site p = site q → nearPort site p = nearPort site q → p = q)
    (hn : ∀ v, v ∉ nearSite site v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ nearSite site v).card ≤ 1)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (nearSite site v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (D : Finset E) (f : E → Bool)
    (he : ∀ b : Bool, ∃ e, f e = b ∧ e ∉ D)
    (h2 : ∀ b v, (∃ j : E × Bool, site j = v ∧ f j.1 = b ∧ j.1 ∉ D) →
      2 ≤ (univ.filter fun j : E × Bool => site j = v ∧ f j.1 = b ∧ j.1 ∉ D).card) :
    6 ≤ (univ.filter fun v => ∃ i j : E × Bool, site i = v ∧ site j = v ∧ f i.1 ≠ f j.1).card := by
  let A (b : Bool) : Finset V := univ.filter fun v => ∀ j : E × Bool, site j = v → f j.1 = b
  let X : Finset V :=
    univ.filter fun v => ∃ i j : E × Bool, site i = v ∧ site j = v ∧ f i.1 ≠ f j.1
  have hfull (b : Bool) (w : V) (j : E × Bool) (hjw : site j = w) (hjb : f j.1 = b) :
      w ∈ A b ∪ X := by
    by_cases h : ∀ i : E × Bool, site i = w → f i.1 = b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · push_neg at h
      obtain ⟨i, hiw, hib⟩ := h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, j, hiw, hjw, by rwa [hjb]⟩)
  by_contra hsmall
  change ¬ 6 ≤ X.card at hsmall
  have hx5 : X.card ≤ 5 := by omega
  have hbig (b : Bool) : 4 ≤ (A b).card := by
    let R (v : V) : Finset (E × Bool) :=
      univ.filter fun j : E × Bool => site j = v ∧ f j.1 = b ∧ j.1 ∉ D
    let U : Finset V :=
      univ.filter fun v => ∃ j : E × Bool, site j = v ∧ f j.1 = b ∧ j.1 ∉ D
    have hU : U.Nonempty := by
      obtain ⟨e, hfe, heD⟩ := he b
      exact ⟨site (e, false), mem_filter.mpr ⟨mem_univ _, (e, false), rfl, hfe, heD⟩⟩
    have htwo (v : V) (hv : v ∈ U) : 2 ≤ (U ∩ nearSite site v).card := by
      have hsub : (R v).image (nearPort site) ⊆ U ∩ nearSite site v := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
        obtain ⟨_, hjv, hjb, hjD⟩ := mem_filter.mp hj
        exact mem_inter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, (j.1, !j.2), rfl, hjb, hjD⟩,
           mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hjv⟩, rfl⟩⟩
      have hinj : Set.InjOn (nearPort site) (R v) := fun p hp q hq hpq =>
        hi p q ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm) hpq
      have hle : (R v).card ≤ (U ∩ nearSite site v).card := by
        simpa only [card_image_of_injOn hinj] using card_le_card hsub
      exact (h2 b v (mem_filter.mp hv).2).trans hle
    have h6 : 6 ≤ U.card := by
      by_contra h
      obtain ⟨v, hv, hd⟩ := hg U hU (by omega)
      have := htwo v hv
      omega
    have hUsub : U ⊆ A b ∪ X := by
      intro w hw
      obtain ⟨j, hjw, hjb, _⟩ := (mem_filter.mp hw).2
      exact hfull b w j hjw hjb
    have hNsub (u : V) (hu : u ∈ A b) : nearSite site u ⊆ A b ∪ X := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
      exact hfull b (nearPort site j) (j.1, !j.2) rfl ((mem_filter.mp hu).2 j (mem_filter.mp hj).2)
    have hnotSub : ¬ U ⊆ X := fun hsub => by
      have := card_le_card hsub
      omega
    obtain ⟨v, hvU, hvX⟩ := not_subset.mp hnotSub
    have hvA : v ∈ A b := (mem_union.mp (hUsub hvU)).resolve_right hvX
    have hunion : (U ∪ nearSite site v).card ≤ (A b).card + X.card :=
      (card_le_card (union_subset hUsub (hNsub v hvA))).trans (card_union_le (A b) X)
    have hinc := card_union_add_card_inter U (nearSite site v)
    have hdv := hdeg v
    have hball := ball_card_ge (nearSite site) (nearSite_symm site) hn hg U htwo hvU
    have h3 : 3 ≤ (A b).card := by omega
    by_contra hlt
    have hA3 : (A b).card = 3 := by omega
    obtain ⟨v₁, hv₁A, hv₁deg⟩ := hg (A b) (card_pos.mp (by omega)) (by omega)
    have hnotSubA : ¬ A b ⊆ insert v₁ (A b ∩ nearSite site v₁) := fun hsub => by
      have h1 := card_le_card hsub
      have h2' := card_insert_le v₁ (A b ∩ nearSite site v₁)
      omega
    obtain ⟨w, hwA, hwNot⟩ := not_subset.mp hnotSubA
    have hwv : w ≠ v₁ := fun h => hwNot (mem_insert.mpr (Or.inl h))
    have hwN : w ∉ nearSite site v₁ := fun h =>
      hwNot (mem_insert.mpr (Or.inr (mem_inter.mpr ⟨hwA, h⟩)))
    let C₁ : Finset V := insert v₁ (nearSite site v₁)
    let C₂ : Finset V := insert w (nearSite site w)
    have hCsub (u : V) (hu : u ∈ A b) : insert u (nearSite site u) ⊆ A b ∪ X :=
      insert_subset (mem_union_left _ hu) (hNsub u hu)
    have hCunion : (C₁ ∪ C₂).card ≤ (A b).card + X.card :=
      (card_le_card (union_subset (hCsub v₁ hv₁A) (hCsub w hwA))).trans (card_union_le (A b) X)
    have hC₁card : 5 ≤ C₁.card := by
      have := hdeg v₁
      rw [card_insert_of_not_mem (hn v₁)]
      omega
    have hC₂card : 5 ≤ C₂.card := by
      have := hdeg w
      rw [card_insert_of_not_mem (hn w)]
      omega
    have hCinc := card_union_add_card_inter C₁ C₂
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (by omega : 1 < (C₁ ∩ C₂).card)
    have hcommon (x : V) (hx : x ∈ C₁ ∩ C₂) : x ∈ nearSite site v₁ ∧ x ∈ nearSite site w := by
      obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
      rcases mem_insert.mp hx₁ with rfl | hxv₁
      · rcases mem_insert.mp hx₂ with h | h
        · exact absurd h.symm hwv
        · exact absurd ((nearSite_symm site w _).mp h) hwN
      · rcases mem_insert.mp hx₂ with rfl | hxw
        · exact absurd hxv₁ hwN
        · exact ⟨hxv₁, hxw⟩
    obtain ⟨hy₁, hy₂⟩ := hcommon y hy
    obtain ⟨hz₁, hz₂⟩ := hcommon z hz
    exact no_four_cycle (nearSite_symm site) hg hy₁ hz₁ hyz
      ((nearSite_symm site w y).mp hy₂) ((nearSite_symm site w z).mp hz₂) hwv
  have hAB : Disjoint (A true) (A false) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨w, hwN⟩ := card_pos.mp (by have := hdeg v; omega : 0 < (nearSite site v).card)
    obtain ⟨j, hj, _⟩ := mem_image.mp hwN
    have hjv : site j = v := (mem_filter.mp hj).2
    have h1 := (mem_filter.mp hv).2 j hjv
    have h2' := (mem_filter.mp hw).2 j hjv
    have := h1.symm.trans h2'
    contradiction
  have hdis (v : V) (hv : v ∈ A true) : Disjoint (nearSite site v) (A false) := by
    refine disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    have h1 : f j.1 = true := (mem_filter.mp hv).2 j (mem_filter.mp hj).2
    have h2' : f j.1 = false := (mem_filter.mp hw').2 (j.1, !j.2) rfl
    have := h1.symm.trans h2'
    contradiction
  have hx : (A true ∪ A false)ᶜ ⊆ X := by
    intro v hv
    have hnt : v ∉ A true := fun h => mem_compl.mp hv (mem_union_left _ h)
    have hnf : v ∉ A false := fun h => mem_compl.mp hv (mem_union_right _ h)
    simp only [A, mem_filter, mem_univ, true_and, not_forall] at hnt hnf
    obtain ⟨i, hiv, hit⟩ := hnt
    obtain ⟨j, hjv, hjf⟩ := hnf
    refine mem_filter.mpr ⟨mem_univ _, i, j, hiv, hjv, fun heq => ?_⟩
    rw [heq] at hit
    cases hfj : f j.1
    · exact hjf hfj
    · exact hit hfj
  exact hsmall ((hsep (A true) (A false) hAB hdis (hbig true) (hbig false)).trans (card_le_card hx))

#print axioms mixed_spread

end CyclePorts
