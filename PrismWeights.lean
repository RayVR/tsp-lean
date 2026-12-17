import PrismPaths
import FreeEndpoints
import PrismCounts

namespace PrismForest

open Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem Valid.mono_iff {S : Finset (V I × V I)} (hS : Valid S)
    (c : Bool) (i : ↑(parts S)) :
    ((firstEnd hS i).2 = c ∧ (lastEnd hS i).2 = c) ↔ monoPart S c i.val := by
  symm
  exact show monoPart S c i.val ↔
      (firstEnd hS i).2 = c ∧ (lastEnd hS i).2 = c by
    unfold monoPart
    rw [hS.ends_eq i]
    simp

private theorem Valid.mixed_iff {S : Finset (V I × V I)} (hS : Valid S)
    (i : ↑(parts S)) :
    (firstEnd hS i).2 ≠ (lastEnd hS i).2 ↔ mixedPart S i.val := by
  symm
  exact show mixedPart S i.val ↔
      (firstEnd hS i).2 ≠ (lastEnd hS i).2 by
    unfold mixedPart monoPart
    rw [hS.ends_eq i]
    cases hfirst : (firstEnd hS i).2 <;>
      cases hlast : (lastEnd hS i).2 <;> simp_all

theorem Valid.mono_card_eq {S : Finset (V I × V I)} (hS : Valid S) (c : Bool) :
    (FreeEndpoints.mono (firstEnd hS) (lastEnd hS) Prod.snd c).card =
      monoCount S c := by
  classical
  unfold FreeEndpoints.mono monoCount
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨i.property, (hS.mono_iff c i).mp hi⟩
  · intro i _ j _ hij
    exact Subtype.ext hij
  · intro C hC
    simp only [mem_filter] at hC
    refine ⟨⟨C, hC.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact (hS.mono_iff c ⟨C, hC.1⟩).mpr hC.2

theorem Valid.mixed_card_eq {S : Finset (V I × V I)} (hS : Valid S) :
    (FreeEndpoints.mixed (firstEnd hS) (lastEnd hS) Prod.snd).card =
      mixedCount S := by
  classical
  unfold FreeEndpoints.mixed mixedCount
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨i.property, (hS.mixed_iff i).mp hi⟩
  · intro i _ j _ hij
    exact Subtype.ext hij
  · intro C hC
    simp only [mem_filter] at hC
    refine ⟨⟨C, hC.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact (hS.mixed_iff ⟨C, hC.1⟩).mpr hC.2

omit [DecidableEq I] in
theorem Valid.monoPart_of_free_of_not_mixed {S : Finset (V I × V I)}
    (_hS : Valid S) {u : V I} (hu : free S u) (hmix : ¬ mixedPart S (part S u)) :
    monoPart S u.2 (part S u) := by
  by_contra hmono
  apply hmix
  have huEnd : u ∈ ends S (part S u) :=
    mem_ends.mpr ⟨mem_part.mpr (linked_refl S u), hu⟩
  cases hrow : u.2
  · refine ⟨hrow ▸ hmono, ?_⟩
    intro hone
    have := hone u huEnd
    simp_all
  · refine ⟨?_, hrow ▸ hmono⟩
    intro hzero
    have := hzero u huEnd
    simp_all

theorem Valid.mem_E_iff_free {S : Finset (V I × V I)} (hS : Valid S)
    (u : V I) :
    u ∈ FreeEndpoints.E (firstEnd hS) (lastEnd hS) ↔ free S u := by
  rw [FreeEndpoints.mem_E_iff]
  constructor
  · rintro ⟨i, hi | hi⟩
    · rw [hi]
      exact hS.firstEnd_free i
    · rw [hi]
      exact hS.lastEnd_free i
  · intro hu
    rcases (hS.free_iff_ends u).mp hu with hu | hu
    · exact ⟨comp S u, Or.inl hu⟩
    · exact ⟨comp S u, Or.inr hu⟩

private theorem comp_eq_iff_linked (S : Finset (V I × V I)) (u v : V I) :
    comp S u = comp S v ↔ linked S u v := by
  constructor
  · intro h
    exact part_eq_iff_linked.mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact part_eq_iff_linked.mpr h

private theorem Valid.mem_M_iff {S : Finset (V I × V I)} (hS : Valid S)
    (c : Bool) (u : V I) :
    u ∈ FreeEndpoints.M (comp S) (firstEnd hS) (lastEnd hS) Prod.snd c ↔
      free S u ∧ mixedPart S (part S u) ∧ u.2 = c := by
  unfold FreeEndpoints.M
  simp only [mem_filter]
  rw [hS.mem_E_iff_free]
  constructor
  · rintro ⟨hu, hmix, hrow⟩
    have hmixed := (hS.mixed_iff (comp S u)).mp (mem_filter.mp hmix).2
    exact ⟨hu, hmixed, hrow⟩
  · rintro ⟨hu, hmix, hrow⟩
    refine ⟨hu, ?_, hrow⟩
    exact mem_filter.mpr ⟨mem_univ _, (hS.mixed_iff (comp S u)).mpr hmix⟩

/-- The residual weight joins different free components in the same row. -/
theorem Valid.y_eq {S : Finset (V I × V I)} (hS : Valid S) (u v : V I) :
    FreeEndpoints.y (comp S) (firstEnd hS) (lastEnd hS) Prod.snd u v =
      if horizontal u v ∧ free S u ∧ free S v ∧ ¬ linked S u v then
        if mixedPart S (part S u) ∧ mixedPart S (part S v) then
          ForestMoments.b (monoCount S u.2) (mixedCount S)
        else ForestMoments.a (monoCount S u.2) (mixedCount S)
      else 0 := by
  let a := firstEnd hS
  let b := lastEnd hS
  have hcomp_a : ∀ i : ↑(parts S), comp S (a i) = i := hS.comp_firstEnd
  have hcomp_b : ∀ i : ↑(parts S), comp S (b i) = i := hS.comp_lastEnd
  by_cases hgood : horizontal u v ∧ free S u ∧ free S v ∧ ¬ linked S u v
  · rw [if_pos hgood]
    rcases hgood with ⟨hh, hu, hv, hnlink⟩
    have hcomp : comp S u ≠ comp S v :=
      fun h => hnlink ((comp_eq_iff_linked S u v).mp h)
    have huE : u ∈ FreeEndpoints.E a b := (hS.mem_E_iff_free u).mpr hu
    have hvE : v ∈ FreeEndpoints.E a b := (hS.mem_E_iff_free v).mpr hv
    have hW (c : Bool) (huc : u.2 = c) (hvc : v.2 = c) :
        FreeEndpoints.W (comp S) a b Prod.snd c u v =
          if mixedPart S (part S u) ∧ mixedPart S (part S v) then
            ForestMoments.b (monoCount S c) (mixedCount S)
          else ForestMoments.a (monoCount S c) (mixedCount S) := by
      have huU : u ∈ FreeEndpoints.D (comp S) a b Prod.snd c ∪
          FreeEndpoints.M (comp S) a b Prod.snd c :=
        (FreeEndpoints.mem_D_union_M_iff hcomp_a hcomp_b c u).mpr ⟨huE, huc⟩
      have hvU : v ∈ FreeEndpoints.D (comp S) a b Prod.snd c ∪
          FreeEndpoints.M (comp S) a b Prod.snd c :=
        (FreeEndpoints.mem_D_union_M_iff hcomp_a hcomp_b c v).mpr ⟨hvE, hvc⟩
      unfold FreeEndpoints.W EndpointMass.w
      rw [if_neg]
      · rw [hS.mono_card_eq c, hS.mixed_card_eq]
        apply if_congr
        · constructor
          · rintro ⟨hum, hvm⟩
            exact ⟨((hS.mem_M_iff c u).mp hum).2.1,
              ((hS.mem_M_iff c v).mp hvm).2.1⟩
          · rintro ⟨hum, hvm⟩
            exact ⟨(hS.mem_M_iff c u).mpr ⟨hu, hum, huc⟩,
              (hS.mem_M_iff c v).mpr ⟨hv, hvm, hvc⟩⟩
        · rfl
        · rfl
      · rintro (heq | hnot | hnot)
        · exact hcomp heq
        · exact hnot huU
        · exact hnot hvU
    have hother (c : Bool) (huc : u.2 ≠ c) :
        FreeEndpoints.W (comp S) a b Prod.snd c u v = 0 :=
      FreeEndpoints.W_eq_zero_of_row_ne_left hcomp_a hcomp_b huc
    unfold FreeEndpoints.y
    simp only [Pi.add_apply]
    cases hrow : u.2
    · have hvrow : v.2 = false := hh.2 ▸ hrow
      rw [hW false hrow hvrow, hother true (by simp [hrow])]
      simp only [add_zero]
    · have hvrow : v.2 = true := hh.2 ▸ hrow
      rw [hother false (by simp [hrow]), hW true hrow hvrow]
      simp only [zero_add]
  · rw [if_neg hgood]
    by_cases hu : free S u
    · by_cases hv : free S v
      · by_cases hlink : linked S u v
        · exact FreeEndpoints.y_eq_zero_of_comp_eq (comp S) a b Prod.snd
            ((comp_eq_iff_linked S u v).mpr hlink)
        · have hrow : u.2 ≠ v.2 := by
            intro hrow
            have hcol : u.1 ≠ v.1 := by
              intro hcol
              apply hlink
              have huv : u = v := Prod.ext hcol hrow
              rw [huv]
              exact linked_refl S v
            exact hgood ⟨⟨hcol, hrow⟩, hu, hv, hlink⟩
          have hWzero (c : Bool) :
              FreeEndpoints.W (comp S) a b Prod.snd c u v = 0 := by
            by_cases huc : u.2 = c
            · have hvc : v.2 ≠ c := fun h => hrow (huc.trans h.symm)
              exact FreeEndpoints.W_eq_zero_of_row_ne_right hcomp_a hcomp_b hvc
            · exact FreeEndpoints.W_eq_zero_of_row_ne_left hcomp_a hcomp_b huc
          unfold FreeEndpoints.y
          change FreeEndpoints.W (comp S) a b Prod.snd false u v +
            FreeEndpoints.W (comp S) a b Prod.snd true u v = 0
          rw [hWzero false, hWzero true, add_zero]
      · apply FreeEndpoints.y_eq_zero_of_not_mem_right (comp S) a b Prod.snd
        exact fun h => hv ((hS.mem_E_iff_free v).mp h)
    · apply FreeEndpoints.y_eq_zero_of_not_mem_left (comp S) a b Prod.snd
      exact fun h => hu ((hS.mem_E_iff_free u).mp h)

#print axioms Valid.mono_card_eq
#print axioms Valid.mixed_card_eq
#print axioms Valid.monoPart_of_free_of_not_mixed
#print axioms Valid.mem_E_iff_free
#print axioms Valid.y_eq

end
end PrismForest
