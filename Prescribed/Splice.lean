import PriceSplice
import SearchLaw.Join

/-!
# Walks across a cut with one common pattern

The interior selects a walk after the exterior fixes the parity on the cut.
Only the exterior supplies copies of the cut edges.
The interior connects its vertices without its root.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V}

omit [Fintype V] [DecidableEq E] in
theorem inside_side_of_not_root {T : Finset E} {e : E}
    (heT : e ∈ T) (hne : ∀ d ∈ T, (sideGraph g S d).1 ≠ (sideGraph g S d).2)
    (heK : e ∉ star (sideGraph g S) none) : e ∈ inside g S := by
  have hel := hne e heT
  by_cases h₁ : (g e).1 ∈ S <;> by_cases h₂ : (g e).2 ∈ S <;>
    simp [inside, star, sideGraph, sideVertex, h₁, h₂] at hel heK ⊢

theorem splice_evenState
    {X Y : Finset E}
    (hX : EvenState (sideGraph g S) X) (hY : EvenState (sideGraph g Sᶜ) Y)
    (hK : X ∩ star (sideGraph g S) none = Y ∩ star (sideGraph g S) none)
    (hXloop : ∀ e ∈ X, (sideGraph g S e).1 ≠ (sideGraph g S e).2)
    (hYloop : ∀ e ∈ Y, (sideGraph g Sᶜ e).1 ≠ (sideGraph g Sᶜ e).2) :
    EvenState g ((X \ star (sideGraph g S) none) ∪ Y) := by
  let K := star (sideGraph g S) none
  let A := X \ K
  let B := Y \ K
  let C := X ∩ K
  have hA : A ⊆ inside g S := by
    intro e he
    exact inside_side_of_not_root (mem_sdiff.mp he).1 hXloop (mem_sdiff.mp he).2
  have hB : B ⊆ inside g Sᶜ := by
    intro e he
    apply inside_side_of_not_root (S := Sᶜ) (mem_sdiff.mp he).1 hYloop
    rw [other_root]
    exact (mem_sdiff.mp he).2
  have hXA : X = A ∪ C := by
    symm
    exact sdiff_union_inter X K
  have hYC : Y = B ∪ C := by
    have hCK : C = Y ∩ K := by exact hK
    rw [hCK]
    symm
    exact sdiff_union_inter Y K
  have he := even_join hA hB (hXA ▸ hX) (hYC ▸ hY)
  have heq : (A ∪ B) ∪ C = (X \ K) ∪ Y := by
    ext e
    by_cases heK : e ∈ K
    · have hmem := Finset.ext_iff.mp hK e
      simp [A, B, C, K, heK] at hmem ⊢
      tauto
    · simp [A, B, C, K, heK]
  rw [← heq]
  exact he

omit [Fintype V] [DecidableEq E] in
private theorem not_star_of_inside {e : E} {v : V}
    (hv : v ∉ S) (he : e ∈ inside g S) : e ∉ star g v := by
  intro hev
  obtain ⟨h₁, h₂⟩ := mem_inside.mp he
  have hn₁ : (g e).1 ≠ v := fun h ↦ hv (h ▸ h₁)
  have hn₂ : (g e).2 ≠ v := fun h ↦ hv (h ▸ h₂)
  simp [star, hn₁, hn₂] at hev

theorem splice_star_left
    {X Y : Finset E}
    (hK : X ∩ star (sideGraph g S) none = Y ∩ star (sideGraph g S) none)
    (hYloop : ∀ e ∈ Y, (sideGraph g Sᶜ e).1 ≠ (sideGraph g Sᶜ e).2)
    (v : S) :
    ((X \ star (sideGraph g S) none) ∪ Y) ∩ star g v.val =
      X ∩ star (sideGraph g S) (some v) := by
  rw [side_star]
  ext e
  let K := star (sideGraph g S) none
  change e ∈ ((X \ K) ∪ Y) ∩ star g v.val ↔ e ∈ X ∩ star g v.val
  by_cases heK : e ∈ K
  · have hmem := Finset.ext_iff.mp hK e
    simp [K, heK] at hmem ⊢
    tauto
  · constructor
    · intro he
      obtain ⟨heZ, heStar⟩ := mem_inter.mp he
      rcases mem_union.mp heZ with heX | heY
      · exact mem_inter.mpr ⟨(mem_sdiff.mp heX).1, heStar⟩
      · have heInside : e ∈ inside g Sᶜ :=
          inside_side_of_not_root (S := Sᶜ) heY hYloop (by rwa [other_root])
        exact (not_star_of_inside (S := Sᶜ) (by simp [v.property]) heInside heStar).elim
    · intro he
      exact mem_inter.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨(mem_inter.mp he).1, heK⟩),
        (mem_inter.mp he).2⟩

theorem splice_star_right
    {X Y : Finset E}
    (hXloop : ∀ e ∈ X, (sideGraph g S e).1 ≠ (sideGraph g S e).2)
    (v : ↥(Sᶜ)) :
    ((X \ star (sideGraph g S) none) ∪ Y) ∩ star g v.val =
      Y ∩ star (sideGraph g Sᶜ) (some v) := by
  rw [side_star]
  ext e
  let K := star (sideGraph g S) none
  change e ∈ ((X \ K) ∪ Y) ∩ star g v.val ↔ e ∈ Y ∩ star g v.val
  constructor
  · intro he
    obtain ⟨heZ, heStar⟩ := mem_inter.mp he
    rcases mem_union.mp heZ with heX | heY
    · have heInside : e ∈ inside g S :=
        inside_side_of_not_root (mem_sdiff.mp heX).1 hXloop (mem_sdiff.mp heX).2
      exact (not_star_of_inside (S := S) (mem_compl.mp v.property) heInside heStar).elim
    · exact mem_inter.mpr ⟨heY, heStar⟩
  · intro he
    exact mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp he).1, (mem_inter.mp he).2⟩

theorem splice_away
    (s : S) (a : ↥(Sᶜ)) {X F Y H : Finset E}
    (hi : Away (sideGraph g S) none (X ∪ F))
    (ho : Away (sideGraph g Sᶜ) (some a) (Y ∪ H)) :
    Away g a.val (((X \ star (sideGraph g S) none) ∪ Y) ∪ (F ∪ H)) := by
  intro f hf u v hu hv
  have haS : a.val ∉ S := mem_compl.mp a.property
  have hne (z : V) (hz : z ∈ S) : z ≠ a.val := by
    rintro rfl
    exact haS hz
  let fi : Option S → Bool := Option.elim' (f s.val) (fun z ↦ f z.val)
  have hfi (z : V) (hz : z ∈ S) : fi (sideVertex S z) = f z := by
    rw [side_some S (⟨z, hz⟩ : S)]
    rfl
  have hh : ∀ p q : S, f p.val = f q.val := by
    intro p q
    have hpq := hi fi (by
      intro e he he₁ he₂
      have heK : e ∉ star (sideGraph g S) none := by simp [star, he₁, he₂]
      have hpS : (g e).1 ∈ S := by
        by_contra hp
        exact he₁ (side_none S hp)
      have hqS : (g e).2 ∈ S := by
        by_contra hq
        exact he₂ (side_none S hq)
      change fi (sideVertex S (g e).1) = fi (sideVertex S (g e).2)
      rw [hfi _ hpS, hfi _ hqS]
      apply hf e
      · rcases mem_union.mp he with heX | heF
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨heX, heK⟩))
        · exact mem_union_right _ (mem_union_left _ heF)
      · exact hne _ hpS
      · exact hne _ hqS) (some p) (some q) (by simp) (by simp)
    simpa [fi] using hpq
  let fo : Option ↥(Sᶜ) → Bool := Option.elim' (f s.val) (fun z ↦ f z.val)
  have hfo (z : V) : fo (sideVertex Sᶜ z) = f z := by
    by_cases hz : z ∈ S
    · rw [side_none Sᶜ (by simpa using hz)]
      exact hh s ⟨z, hz⟩
    · have hz' : z ∈ Sᶜ := mem_compl.mpr hz
      rw [side_some Sᶜ (⟨z, hz'⟩ : ↥(Sᶜ))]
      rfl
  rw [← hfo u, ← hfo v]
  apply ho fo
  · intro e he he₁ he₂
    simp only [sideGraph, hfo]
    apply hf e
    · rcases mem_union.mp he with heY | heH
      · exact mem_union_left _ (mem_union_right _ heY)
      · exact mem_union_right _ (mem_union_right _ heH)
    · exact mt (side_root a _).mpr he₁
    · exact mt (side_root a _).mpr he₂
  · exact mt (side_root a _).mp hu
  · exact mt (side_root a _).mp hv

theorem splice_completion_root
    (a : ↥(Sᶜ)) {X F H : Finset E}
    (hFK : Disjoint F (star (sideGraph g S) none))
    (hXloop : ∀ e ∈ X ∪ F, (sideGraph g S e).1 ≠ (sideGraph g S e).2)
    (hH : Disjoint H (star (sideGraph g Sᶜ) (some a))) :
    Disjoint (F ∪ H) (star g a.val) := by
  rw [disjoint_left]
  intro e heD heStar
  rcases mem_union.mp heD with heF | heH
  · have heK : e ∉ star (sideGraph g S) none := fun heK ↦
      disjoint_left.mp hFK heF heK
    have heInside : e ∈ inside g S :=
      inside_side_of_not_root (mem_union_right X heF) hXloop heK
    exact not_star_of_inside (mem_compl.mp a.property) heInside heStar
  · apply disjoint_left.mp hH heH
    rwa [side_star]

theorem splice_walk_data
    (s : S) (a : ↥(Sᶜ)) {X F Y H : Finset E}
    (hX : EvenState (sideGraph g S) X)
    (hY : EvenState (sideGraph g Sᶜ) Y)
    (hK : X ∩ star (sideGraph g S) none = Y ∩ star (sideGraph g S) none)
    (hi : Away (sideGraph g S) none (X ∪ F))
    (ho : Away (sideGraph g Sᶜ) (some a) (Y ∪ H))
    (hFK : Disjoint F (star (sideGraph g S) none))
    (hXloop : ∀ e ∈ X ∪ F, (sideGraph g S e).1 ≠ (sideGraph g S e).2)
    (hYloop : ∀ e ∈ Y ∪ H, (sideGraph g Sᶜ e).1 ≠ (sideGraph g Sᶜ e).2) :
    EvenState g ((X \ star (sideGraph g S) none) ∪ Y) ∧
      Away g a.val (((X \ star (sideGraph g S) none) ∪ Y) ∪ (F ∪ H)) ∧
      (∀ v : S, ((X \ star (sideGraph g S) none) ∪ Y) ∩ star g v.val =
        X ∩ star (sideGraph g S) (some v)) ∧
      (∀ v : ↥(Sᶜ), ((X \ star (sideGraph g S) none) ∪ Y) ∩ star g v.val =
        Y ∩ star (sideGraph g Sᶜ) (some v)) ∧
      (Disjoint H (star (sideGraph g Sᶜ) (some a)) →
        Disjoint (F ∪ H) (star g a.val)) := by
  have hXloop' : ∀ e ∈ X, (sideGraph g S e).1 ≠ (sideGraph g S e).2 := by
    intro e he
    exact hXloop e (mem_union_left _ he)
  have hYloop' : ∀ e ∈ Y, (sideGraph g Sᶜ e).1 ≠ (sideGraph g Sᶜ e).2 := by
    intro e he
    exact hYloop e (mem_union_left _ he)
  refine ⟨splice_evenState hX hY hK hXloop' hYloop', splice_away s a hi ho,
    fun v ↦ splice_star_left hK hYloop' v, fun v ↦ splice_star_right hXloop' v, ?_⟩
  intro hH
  exact splice_completion_root a hFK hXloop hH

#print axioms splice_walk_data

end
end RailBridge.Paired
