import QuartetSolver

/-!
The quartet defect changes by at most the number of touched cities.
-/

namespace TourDecomposition.Quartet

open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Two tables agree away from the touched cities. -/
def AgreesOff (D : Finset V) (q q' : V → V → ℚ) : Prop :=
  ∀ u, u ∉ D → ∀ v, v ∉ D → q u v = q' u v

/-- A strict binary tree covers all cities. -/
def GloballyStrict (q : V → V → ℚ) : Prop :=
  ∃ t : TreeBalance.BinTree V, t.DisjointSubtrees ∧ t.leaves = univ ∧
    ∀ A ∈ t.sides, StrictOn q univ A

omit [Fintype V] [LinearOrder V] in
private theorem wins_congr_on {q q' : V → V → ℚ} {S : Finset V}
    (h : ∀ u ∈ S, ∀ v ∈ S, q u v = q' u v)
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    Wins q a b c d ↔ Wins q' a b c d := by
  simp only [Wins,h a ha b hb,h c hc d hd,h a ha c hc,h b hb d hd,
    h a ha d hd,h b hb c hc]

omit [Fintype V] in
private theorem good_of_congr {q q' : V → V → ℚ} {S : Finset V}
    (h : ∀ u ∈ S, ∀ v ∈ S, q u v = q' u v) : Good q S → Good q' S := by
  intro hg r hr a ha b hb c hc hab hac hbc
  have haS : a ∈ S := mem_of_mem_erase ha
  have hbS : b ∈ S := mem_of_mem_erase hb
  have hcS : c ∈ S := mem_of_mem_erase hc
  have hdata := hg r hr a ha b hb c hc hab hac hbc
  constructor
  · simpa only [close,wins_congr_on h haS hbS hcS hr,
      wins_congr_on h hbS haS hcS hr,wins_congr_on h haS hcS hbS hr,
      wins_congr_on h hbS hcS haS hr] using hdata.1
  · intro d hd had hbd hcd
    have hdS : d ∈ S := mem_of_mem_erase hd
    simpa only [close,wins_congr_on h haS hbS hcS hr,
      wins_congr_on h haS hcS hdS hr,wins_congr_on h haS hbS hdS hr,
      wins_congr_on h hbS hcS hdS hr,wins_congr_on h haS hdS hcS hr,
      wins_congr_on h hbS hdS hcS hr,wins_congr_on h haS hbS hcS hdS] using
      hdata.2 d hd had hbd hcd

omit [Fintype V] in
theorem good_congr {q q' : V → V → ℚ} {S : Finset V}
    (h : ∀ u ∈ S, ∀ v ∈ S, q u v = q' u v) : Good q S ↔ Good q' S := by
  constructor
  · exact good_of_congr h
  · exact good_of_congr fun u hu v hv => (h u hu v hv).symm

theorem good_of_agreesOff {q q' : V → V → ℚ} {D S : Finset V}
    (h : AgreesOff D q q') (hS : S ⊆ Dᶜ) : Good q S ↔ Good q' S := by
  apply good_congr
  intro u hu v hv
  exact h u (mem_compl.mp (hS hu)) v (mem_compl.mp (hS hv))

/-- Touching `D` increases the minimum defect by at most `D.card`. -/
theorem exceptions_card_le_add {q q' : V → V → ℚ} {D : Finset V}
    (h : AgreesOff D q q') :
    (exceptions q).card ≤ (exceptions q').card + D.card := by
  let E := exceptions q'
  let S := (E ∪ D)ᶜ
  have hsubE : S ⊆ Eᶜ := by
    intro x hx
    exact mem_compl.mpr fun hxE => mem_compl.mp hx (mem_union_left D hxE)
  have hsubD : S ⊆ Dᶜ := by
    intro x hx
    exact mem_compl.mpr fun hxD => mem_compl.mp hx (mem_union_right E hxD)
  have hgood' : Good q' S := (exceptions_spec q').1.subset hsubE
  have hgood : Good q S := (good_of_agreesOff h hsubD).mpr hgood'
  calc
    (exceptions q).card ≤ (E ∪ D).card := (exceptions_spec q).2 (E ∪ D) hgood
    _ ≤ E.card + D.card := Finset.card_union_le E D
    _ = (exceptions q').card + D.card := rfl

/-- The two defect sizes differ by at most the number of touched cities. -/
theorem exceptions_card_distance {q q' : V → V → ℚ} {D : Finset V}
    (h : AgreesOff D q q') :
    (exceptions q).card ≤ (exceptions q').card + D.card ∧
      (exceptions q').card ≤ (exceptions q).card + D.card := by
  exact ⟨exceptions_card_le_add h,
    exceptions_card_le_add (q := q') (q' := q) (fun u hu v hv => (h u hu v hv).symm)⟩

/-- The number of touched cities bounds the absolute difference. -/
theorem exceptions_card_abs_sub_le {q q' : V → V → ℚ} {D : Finset V}
    (h : AgreesOff D q q') :
    Int.natAbs (((exceptions q).card : ℤ) - (exceptions q').card) ≤ D.card := by
  obtain ⟨h₁,h₂⟩ := exceptions_card_distance h
  omega

/-- A symmetric globally strict table has no exceptions. -/
theorem exceptions_eq_empty_of_global {q : V → V → ℚ}
    (hs : ∀ u v, q u v = q v u) (hg : GloballyStrict q) : exceptions q = ∅ := by
  obtain ⟨t,ht,hu,hstrict⟩ := hg
  have hgood : Good q univ := good_of_tree hs ht hu hstrict
  have hcard : (exceptions q).card = 0 := Nat.eq_zero_of_le_zero
    ((exceptions_spec q).2 ∅ (by simpa using hgood))
  exact Finset.card_eq_zero.mp hcard

/-- The quartet defect is a lower bound on the number of cities in a repair. -/
theorem defect_le_touch_repair {q q' : V → V → ℚ} {D : Finset V}
    (h : AgreesOff D q q') (hs : ∀ u v, q' u v = q' v u)
    (hg : GloballyStrict q') : (exceptions q).card ≤ D.card := by
  have hb := exceptions_card_le_add h
  rw [exceptions_eq_empty_of_global hs hg,Finset.card_empty,zero_add] at hb
  exact hb

/-- The same bound holds after a gauge shift on one table. -/
theorem exceptions_card_distance_gauge {q q' : V → V → ℚ} (p : V → ℚ)
    {D : Finset V} (h : AgreesOff D (fun u v => q u v + p u + p v) q') :
    (exceptions q).card ≤ (exceptions q').card + D.card ∧
      (exceptions q').card ≤ (exceptions q).card + D.card := by
  rw [← exceptions_gauge q p]
  exact exceptions_card_distance h

/-- One endpoint of each corrupt edge suffices. The orientation of the edge is arbitrary. -/
theorem exceptions_card_distance_edges {q q' : V → V → ℚ}
    (E : Finset (V × V))
    (h : ∀ u v, q u v ≠ q' u v → (u,v) ∈ E ∨ (v,u) ∈ E) :
    (exceptions q).card ≤ (exceptions q').card + E.card ∧
      (exceptions q').card ≤ (exceptions q).card + E.card := by
  let D := E.image Prod.fst
  have hagree : AgreesOff D q q' := by
    intro u hu v hv
    by_contra hne
    rcases h u v hne with h₁|h₂
    · exact hu (Finset.mem_image.mpr ⟨(u,v),h₁,rfl⟩)
    · exact hv (Finset.mem_image.mpr ⟨(v,u),h₂,rfl⟩)
  obtain ⟨h₁,h₂⟩ := exceptions_card_distance hagree
  have hcard : D.card ≤ E.card := Finset.card_image_le
  exact ⟨h₁.trans (Nat.add_le_add_left hcard _),
    h₂.trans (Nat.add_le_add_left hcard _)⟩

#print axioms good_congr
#print axioms exceptions_card_le_add
#print axioms exceptions_card_distance
#print axioms exceptions_card_abs_sub_le
#print axioms exceptions_eq_empty_of_global
#print axioms defect_le_touch_repair
#print axioms exceptions_card_distance_gauge
#print axioms exceptions_card_distance_edges

end TourDecomposition.Quartet
