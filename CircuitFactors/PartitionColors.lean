import CircuitFactors.Exterior

/-!
# Balance colors on partition borders
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
/-- An even symmetric difference preserves parity on a marked set. -/
theorem delta_parity {A B T : Finset E} (hD : Even ((A ∆ B) ∩ T).card) :
    (B ∩ T).card % 2 = (A ∩ T).card % 2 := by
  have h := sum_symmDiff (A ∩ T) (B ∩ T) fun _ => (1 : ZMod 2)
  rw [show (A ∩ T) ∆ (B ∩ T) = (A ∆ B) ∩ T by
    ext; simp only [mem_symmDiff, mem_inter]; tauto] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, ZMod.eq_zero_iff_even.mpr hD] at h
  have h' : ((B ∩ T).card : ZMod 2) = ((A ∩ T).card : ZMod 2) := by
    have he : ∀ x y : ZMod 2, 0 = x + y → y = x := by decide
    exact he _ _ h
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h'

private theorem part_border_count (C : Finpartition (univ : Finset V))
    (e : E) (heD : e ∈ C.parts.biUnion (border g)) :
    (C.parts.filter fun A => e ∈ border g A).card = 2 := by
  obtain ⟨B, hB, heB⟩ := mem_biUnion.mp heD
  let u := (g e).1
  let v := (g e).2
  have huv : C.part u ≠ C.part v := by
    intro huv
    apply mem_border.mp heB
    constructor
    · intro huB
      have hu := C.part_eq_of_mem hB huB
      exact (C.part_eq_iff_mem hB).mp (huv.symm.trans hu)
    · intro hvB
      have hv := C.part_eq_of_mem hB hvB
      exact (C.part_eq_iff_mem hB).mp (huv.trans hv)
  have hfilter : C.parts.filter (fun A => e ∈ border g A) =
      {C.part u, C.part v} := by
    ext A
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hA, heA⟩
      by_cases huA : u ∈ A
      · exact .inl (C.part_eq_of_mem hA huA).symm
      · have hvA : v ∈ A := by
          by_contra hvA
          exact mem_border.mp heA (iff_of_false huA hvA)
        exact .inr (C.part_eq_of_mem hA hvA).symm
    · rintro (rfl | rfl)
      · refine ⟨C.part_mem.mpr (mem_univ u), ?_⟩
        apply mem_border.mpr
        have hu : u ∈ C.part u := C.mem_part (mem_univ u)
        have hv : v ∉ C.part u := fun hv => huv.symm
          ((C.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u)).mp hv)
        exact fun hiff => hv (hiff.mp hu)
      · refine ⟨C.part_mem.mpr (mem_univ v), ?_⟩
        apply mem_border.mpr
        have hv : v ∈ C.part v := C.mem_part (mem_univ v)
        have hu : u ∉ C.part v := fun hu => huv
          ((C.mem_part_iff_part_eq_part (mem_univ u) (mem_univ v)).mp hu)
        exact fun hiff => hu (hiff.mpr hv)
  rw [hfilter, card_pair huv]

private theorem split_border_count (C : Finpartition (univ : Finset V))
    (L : Finset V → Finset E)
    (hL : ∀ A ∈ C.parts, L A ⊆ border g A)
    (e : E) (heD : e ∈ C.parts.biUnion (border g)) :
    (univ.filter fun j : ↥C.parts × Bool => e ∈
      if j.2 then L j.1.val else border g j.1.val \ L j.1.val).card = 2 := by
  rw [card_filter, Fintype.sum_prod_type]
  have hone (A : Finset V) (hA : A ∈ C.parts) :
      ((if e ∈ L A then 1 else 0) +
        if e ∈ border g A \ L A then 1 else 0) =
          if e ∈ border g A then 1 else 0 := by
    by_cases heL : e ∈ L A
    · have heA := hL A hA heL
      simp [heL, heA]
    · by_cases heA : e ∈ border g A <;> simp [heL, heA]
  simp_rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  calc
    _ = ∑ A : ↥C.parts, if e ∈ border g A.val then 1 else 0 :=
      sum_congr rfl fun A _ => hone A.val A.property
    _ = ∑ A ∈ C.parts.attach, if e ∈ border g A.val then 1 else 0 := by
      rw [univ_eq_attach]
    _ = ∑ A ∈ C.parts, if e ∈ border g A then 1 else 0 :=
      sum_attach C.parts (fun A => if e ∈ border g A then 1 else 0)
    _ = (C.parts.filter fun A => e ∈ border g A).card := by rw [card_filter]
    _ = 2 := part_border_count C e heD

/-- Balance the old marks and split every large marked part border. -/
theorem partition_colors (C : Finpartition (univ : Finset V))
    (L : Finset V → Finset E) (X : Finset E)
    (h : ∀ A ∈ C.parts, L A ⊆ border g A ∧ Even (L A).card ∧
      Even (border g A).card ∧ Even (X ∩ border g A).card) :
    let D := C.parts.biUnion (border g)
    ∃ Y ⊆ D, ∀ A ∈ C.parts,
      Even (Y ∩ border g A).card ∧ Even ((X ∆ Y) ∩ L A).card ∧
        (4 ≤ (L A).card →
          (Y ∩ L A).Nonempty ∧ (L A \ Y).Nonempty) := by
  let D := C.parts.biUnion (border g)
  let J := ↥C.parts × Bool
  let s : J → Finset E := fun j =>
    if j.2 then L j.1.val else border g j.1.val \ L j.1.val
  have hborder (A : Finset V) (hA : A ∈ C.parts) : border g A ⊆ D := by
    exact subset_biUnion_of_mem (border g) hA
  have hs (j : J) : s j ⊆ D := by
    rcases j with ⟨⟨A, hA⟩, b⟩
    cases b
    · exact sdiff_subset.trans (hborder A hA)
    · exact (h A hA).1.trans (hborder A hA)
  have heven (j : J) : Even (s j).card := by
    rcases j with ⟨⟨A, hA⟩, b⟩
    cases b
    · rw [show s (⟨⟨A, hA⟩, false⟩ : J) = border g A \ L A by rfl,
          card_sdiff (h A hA).1]
      obtain ⟨m, hm⟩ := (h A hA).2.2.1
      obtain ⟨k, hk⟩ := (h A hA).2.1
      refine ⟨m - k, ?_⟩
      have hcard := card_le_card (h A hA).1
      omega
    · exact (h A hA).2.1
  have htwo (e : E) (heD : e ∈ D) :
      (univ.filter fun j : J => e ∈ s j).card = 2 := by
    simpa [J, s] using split_border_count C L (fun A hA => (h A hA).1) e heD
  obtain ⟨Y, hYD, hparity, hsplit⟩ := exterior_balance
    (D := D) (X := X ∩ D) inter_subset_right s hs heven htwo
  refine ⟨Y, hYD, ?_⟩
  intro A hA
  have hLD := (h A hA).1.trans (hborder A hA)
  have hBD := hborder A hA
  have hqL : Even ((((X ∩ D) ∆ Y) ∩ L A).card) :=
    hparity ⟨⟨A, hA⟩, true⟩
  have hqR : Even ((((X ∩ D) ∆ Y) ∩ (border g A \ L A)).card) :=
    hparity ⟨⟨A, hA⟩, false⟩
  have hqB : Even ((((X ∩ D) ∆ Y) ∩ border g A).card) := by
    have hdis : Disjoint (((X ∩ D) ∆ Y) ∩ L A)
        (((X ∩ D) ∆ Y) ∩ (border g A \ L A)) := by
      refine disjoint_left.mpr fun e heL heR => ?_
      exact (mem_sdiff.mp (mem_inter.mp heR).2).2 (mem_inter.mp heL).2
    have hset : (((X ∩ D) ∆ Y) ∩ L A) ∪
        (((X ∩ D) ∆ Y) ∩ (border g A \ L A)) =
          ((X ∩ D) ∆ Y) ∩ border g A := by
      ext e
      simp only [mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (heL | heR)
        · exact ⟨heL.1, (h A hA).1 heL.2⟩
        · exact ⟨heR.1, heR.2.1⟩
      · rintro ⟨hq, heB⟩
        by_cases heL : e ∈ L A
        · exact .inl ⟨hq, heL⟩
        · exact .inr ⟨hq, heB, heL⟩
    rw [← hset, card_union_of_disjoint hdis]
    exact hqL.add hqR
  have hXB : (X ∩ D) ∩ border g A = X ∩ border g A := by
    ext e
    simp only [mem_inter]
    constructor
    · tauto
    · rintro ⟨heX, heB⟩
      exact ⟨⟨heX, hBD heB⟩, heB⟩
  have hdelta (T : Finset E) (ht : T ⊆ D) :
      ((X ∩ D) ∆ Y) ∩ T = (X ∆ Y) ∩ T := by
    ext e
    by_cases he : e ∈ T
    · simp [he,ht he,mem_symmDiff]
    simp [he]
  rw [hdelta _ hBD] at hqB
  have hYB : Even (Y ∩ border g A).card := by
    rw [Nat.even_iff,delta_parity hqB]
    exact Nat.even_iff.mp (h A hA).2.2.2
  refine ⟨hYB, ?_, ?_⟩
  · rw [← hdelta _ hLD]
    exact hqL
  · intro hfour
    have hs' := hsplit ⟨⟨A, hA⟩, true⟩ (by simpa [s] using hfour)
    refine ⟨by simpa [s] using hs'.1, ?_⟩
    have hset : (D \ Y) ∩ L A = L A \ Y := by
      ext e
      simp only [mem_inter, mem_sdiff]
      tauto
    rw [← hset]
    simpa [s] using hs'.2

#print axioms partition_colors

end
end RailBridge.Paired
