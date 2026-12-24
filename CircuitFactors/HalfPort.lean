import CycleMidpoint.Signs
import CycleMidpoint.Minority

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
private theorem color_border_eq {A U : Finset V} {D : Finset E} {b : V → Bool}
    (hD : D ⊆ inside g A ∪ border g A)
    (hb : ∀ e ∈ D ∩ inside g A, b (g e).1 ≠ b (g e).2)
    (hUA : U ⊆ A)
    (hclosed : Disjoint (D ∩ inside g A) (border g U))
    (hports : Disjoint (D ∩ border g A) (border g U)) :
    D ∩ border g (U.filter fun v => b v = false) =
      (D ∩ inside g A) ∩ inside g U := by
  ext e
  simp only [mem_inter]
  constructor
  · rintro ⟨heD, hecut⟩
    rcases mem_union.mp (hD heD) with heI | heB
    · have hsame : (g e).1 ∈ U ↔ (g e).2 ∈ U := by
        by_contra hn
        have heC : e ∈ D ∩ inside g A := mem_inter.mpr ⟨heD, heI⟩
        exact Finset.disjoint_left.mp hclosed heC (mem_border.mpr hn)
      have hboth : (g e).1 ∈ U ∧ (g e).2 ∈ U := by
        by_cases h₁ : (g e).1 ∈ U
        · exact ⟨h₁, hsame.mp h₁⟩
        · have h₂ : (g e).2 ∉ U := fun h => h₁ (hsame.mpr h)
          simp [mem_border, h₁, h₂] at hecut
      exact ⟨⟨heD, heI⟩, mem_inside.mpr hboth⟩
    · have hsome : (g e).1 ∈ U ∨ (g e).2 ∈ U := by
        by_cases h₁ : (g e).1 ∈ U
        · exact .inl h₁
        · by_cases h₂ : (g e).2 ∈ U
          · exact .inr h₂
          · simp [mem_border, h₁, h₂] at hecut
      have hnotboth : ¬((g e).1 ∈ U ∧ (g e).2 ∈ U) := by
        rintro ⟨h₁, h₂⟩
        exact mem_border.mp heB (iff_of_true (hUA h₁) (hUA h₂))
      have hcross : e ∈ border g U := by
        rw [mem_border]
        tauto
      have heP : e ∈ D ∩ border g A := mem_inter.mpr ⟨heD, heB⟩
      exact (Finset.disjoint_left.mp hports heP hcross).elim
  · rintro ⟨⟨heD, heI⟩, heU⟩
    refine ⟨heD, ?_⟩
    rw [mem_border]
    have hcolor := hb e (mem_inter.mpr ⟨heD, heI⟩)
    have hends := mem_inside.mp heU
    simp only [mem_filter, hends.1, hends.2, true_and]
    cases h₁ : b (g e).1 <;> cases h₂ : b (g e).2 <;>
      simp [h₁, h₂] at hcolor ⊢

omit [Fintype V] in
private theorem internal_even_of_no_ports
    (hl : ∀ e, (g e).1 ≠ (g e).2) {A U : Finset V} {D : Finset E} {b : V → Bool}
    (hD : D ⊆ inside g A ∪ border g A)
    (hb : ∀ e ∈ D ∩ inside g A, b (g e).1 ≠ b (g e).2)
    (hv : ∀ v ∈ A, Even (D ∩ star g v).card)
    (hUA : U ⊆ A)
    (hclosed : Disjoint (D ∩ inside g A) (border g U))
    (hports : Disjoint (D ∩ border g A) (border g U)) :
    Even ((D ∩ inside g A) ∩ inside g U).card := by
  let U₀ := U.filter fun v => b v = false
  have hborder : D ∩ border g U₀ = (D ∩ inside g A) ∩ inside g U := by
    exact color_border_eq hD hb hUA hclosed hports
  have hinside : D ∩ inside g U₀ = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨heD, heI⟩ := mem_inter.mp he
    have hends := mem_inside.mp heI
    have hU₁ := (mem_filter.mp hends.1).1
    have hU₂ := (mem_filter.mp hends.2).1
    have heA : e ∈ inside g A := mem_inside.mpr ⟨hUA hU₁, hUA hU₂⟩
    have hcolor := hb e (mem_inter.mpr ⟨heD, heA⟩)
    have hc₁ := (mem_filter.mp hends.1).2
    have hc₂ := (mem_filter.mp hends.2).2
    rw [hc₁, hc₂] at hcolor
    exact hcolor rfl
  have hdegree := CycleMidpoint.shore_degrees hl D U₀
  rw [hborder, hinside] at hdegree
  simp only [card_empty, mul_zero, add_zero] at hdegree
  rw [← hdegree]
  refine sum_induction (fun v => (D ∩ star g v).card)
    Even (fun _ _ => Even.add) Even.zero (fun v hv₀ => ?_)
  exact hv v (hUA (mem_filter.mp hv₀).1)

omit [Fintype V] in
private theorem port_border_eq {A U : Finset V} {D : Finset E}
    (hD : D ⊆ inside g A ∪ border g A)
    (hclosed : Disjoint (D ∩ inside g A) (border g U)) :
    D ∩ border g U = (D ∩ border g A) ∩ border g U := by
  ext e
  simp only [mem_inter]
  constructor
  · rintro ⟨heD, heU⟩
    refine ⟨⟨heD, ?_⟩, heU⟩
    rcases mem_union.mp (hD heD) with heI | heB
    · have heC : e ∈ D ∩ inside g A := mem_inter.mpr ⟨heD, heI⟩
      exact (Finset.disjoint_left.mp hclosed heC heU).elim
    · exact heB
  · rintro ⟨⟨heD, _⟩, heU⟩
    exact ⟨heD, heU⟩

/-- The internal edges can realize half the marked incidence modulo two at each vertex. -/
theorem half_port (hl : ∀ e, (g e).1 ≠ (g e).2) {A : Finset V} {D X : Finset E}
    (hD : D ⊆ inside g A ∪ border g A)
    (hb : ∃ b : V → Bool, ∀ e ∈ D ∩ inside g A, b (g e).1 ≠ b (g e).2)
    (hi : Even (D ∩ inside g A).card)
    (hc : (D ∩ border g A).card = 2)
    (hv : ∀ v ∈ A, Even (D ∩ star g v).card)
    (hx : (X ∩ (D ∩ border g A)).card = 1) :
    ∃ R ⊆ D ∩ inside g A, ∀ v ∈ A,
      ((R ∪ (X ∩ (D ∩ border g A))) ∩ star g v).card % 2 =
        ((D ∩ star g v).card / 2) % 2 := by
  obtain ⟨b, hb⟩ := hb
  let C := D ∩ inside g A
  let B := D ∩ border g A
  let P := X ∩ B
  have hC : C = D ∩ inside g A := rfl
  have hBcard : B.card = 2 := hc
  have hPcard : P.card = 1 := hx
  have hPB : P ⊆ B := inter_subset_right
  let z : V → ZMod 2 := fun w =>
    if w ∈ A then (((D ∩ star g w).card / 2 : ℕ) : ZMod 2) +
      ((P ∩ star g w).card : ZMod 2) else 0
  have hcompatible : ∀ u, (∀ e ∈ C, Binary.diff g u e = 0) →
      ∑ w, z w * u w = 0 := by
    intro u hu
    let U := A.filter fun w => u w = 1
    have hUA : U ⊆ A := filter_subset _ _
    have hclosed : Disjoint C (border g U) := by
      apply Finset.disjoint_left.mpr
      intro e heC heU
      have heu := hu e heC
      rw [Binary.diff, sub_eq_zero] at heu
      have heI : e ∈ inside g A := (mem_inter.mp (hC ▸ heC)).2
      have hends := mem_inside.mp heI
      rw [mem_border] at heU
      simp [U, hends.1, hends.2, heu] at heU
    have hDBU : D ∩ border g U = B ∩ border g U := by
      simpa [C, B] using port_border_eq hD hclosed
    have hsumEven : Even (∑ v ∈ U, (D ∩ star g v).card) := by
      refine sum_induction (fun v => (D ∩ star g v).card)
        Even (fun _ _ => Even.add) Even.zero (fun v hvU => ?_)
      exact hv v (hUA hvU)
    have hdegree := CycleMidpoint.shore_degrees hl D U
    have hBUeven : Even (B ∩ border g U).card := by
      rw [hdegree, hDBU] at hsumEven
      exact (Nat.even_add.mp hsumEven).mpr (even_two_mul _)
    have hBUle : (B ∩ border g U).card ≤ 2 := by
      exact (card_le_card inter_subset_left).trans_eq hBcard
    have hBU : (B ∩ border g U).card = 0 ∨ (B ∩ border g U).card = 2 := by
      obtain ⟨k, hk⟩ := hBUeven
      omega
    have hPU : (P ∩ border g U).card = (B ∩ border g U).card / 2 := by
      rcases hBU with hzero | htwo
      · have hempty : B ∩ border g U = ∅ := card_eq_zero.mp hzero
        have : P ∩ border g U = ∅ := by
          apply eq_empty_iff_forall_not_mem.mpr
          intro e he
          exact (by simpa [hempty] using mem_inter.mpr ⟨hPB (mem_inter.mp he).1,
            (mem_inter.mp he).2⟩)
        rw [this, hzero]
        simp
      · have hEq : B ∩ border g U = B := by
          apply eq_of_subset_of_card_le inter_subset_left
          rw [htwo, hBcard]
        have hPcross : P ∩ border g U = P := by
          apply inter_eq_left.mpr
          intro e heP
          have heB : e ∈ B := hPB heP
          exact (mem_inter.mp (hEq.symm ▸ heB)).2
        rw [hPcross, hPcard, htwo]
    have hCUeven : Even (C ∩ inside g U).card := by
      rcases hBU with hzero | htwo
      · have hports : Disjoint B (border g U) := by
          rw [disjoint_iff_inter_eq_empty]
          exact card_eq_zero.mp hzero
        exact internal_even_of_no_ports hl hD hb hv hUA hclosed
          (by simpa [B] using hports)
      · let W := A \ U
        have hWA : W ⊆ A := sdiff_subset
        have hclosedW : Disjoint C (border g W) := by
          apply Finset.disjoint_left.mpr
          intro e heC heW
          have heI : e ∈ inside g A := (mem_inter.mp heC).2
          have hsameU : (g e).1 ∈ U ↔ (g e).2 ∈ U := by
            have hn := Finset.disjoint_left.mp hclosed heC
            rw [mem_border] at hn
            exact not_not.mp hn
          rw [mem_border] at heW
          have hends := mem_inside.mp heI
          simp only [W, mem_sdiff, hends.1, hends.2, true_and] at heW
          exact heW (not_iff_not.mpr hsameU)
        have hBcross : B ∩ border g U = B := by
          apply eq_of_subset_of_card_le inter_subset_left
          rw [htwo, hBcard]
        have hportsW : Disjoint B (border g W) := by
          apply Finset.disjoint_left.mpr
          intro e heB heW
          have heU := (mem_inter.mp (hBcross.symm ▸ heB)).2
          have heA := (mem_inter.mp heB).2
          rw [mem_border] at heA heU heW
          simp only [W, mem_sdiff] at heW
          tauto
        have hCWeven : Even (C ∩ inside g W).card :=
          internal_even_of_no_ports hl hD hb hv hWA hclosedW
            (by simpa [B] using hportsW)
        have hpartition : C = (C ∩ inside g U) ∪ (C ∩ inside g W) := by
          ext e
          simp only [mem_union, mem_inter]
          constructor
          · intro heC
            have heI := mem_inside.mp (mem_inter.mp heC).2
            have hsame : (g e).1 ∈ U ↔ (g e).2 ∈ U := by
              have hn := Finset.disjoint_left.mp hclosed heC
              rw [mem_border] at hn
              exact not_not.mp hn
            by_cases hU : (g e).1 ∈ U
            · exact .inl ⟨heC, mem_inside.mpr ⟨hU, hsame.mp hU⟩⟩
            · exact .inr ⟨heC, mem_inside.mpr
                ⟨mem_sdiff.mpr ⟨heI.1, hU⟩,
                  mem_sdiff.mpr ⟨heI.2, fun h => hU (hsame.mpr h)⟩⟩⟩
          · rintro (⟨heC, _⟩ | ⟨heC, _⟩) <;> exact heC
        have hdisj : Disjoint (C ∩ inside g U) (C ∩ inside g W) := by
          apply Finset.disjoint_left.mpr
          intro e heU heW
          have h₁ := (mem_inside.mp (mem_inter.mp heU).2).1
          have h₂ := (mem_inside.mp (mem_inter.mp heW).2).1
          exact (mem_sdiff.mp h₂).2 h₁
        have hcard : C.card = (C ∩ inside g U).card + (C ∩ inside g W).card := by
          calc
            C.card = ((C ∩ inside g U) ∪ (C ∩ inside g W)).card :=
              congrArg card hpartition
            _ = (C ∩ inside g U).card + (C ∩ inside g W).card :=
              card_union_of_disjoint hdisj
        rw [hcard] at hi
        exact (Nat.even_add.mp hi).mpr hCWeven
    have hinsideU : D ∩ inside g U = C ∩ inside g U := by
      ext e
      simp only [mem_inter]
      constructor
      · rintro ⟨heD, heU⟩
        have hends := mem_inside.mp heU
        have heC : e ∈ C := by
          rw [hC]
          exact mem_inter.mpr ⟨heD, mem_inside.mpr ⟨hUA hends.1, hUA hends.2⟩⟩
        exact ⟨heC, heU⟩
      · rintro ⟨heC, heU⟩
        have heD := (mem_inter.mp (hC ▸ heC)).1
        exact ⟨heD, heU⟩
    let qsum := ∑ v ∈ U, (D ∩ star g v).card / 2
    have hhalf : 2 * qsum = ∑ v ∈ U, (D ∩ star g v).card := by
      rw [mul_sum]
      apply sum_congr rfl
      intro w hwU
      obtain ⟨k, hk⟩ := hv w (hUA hwU)
      omega
    have hqsum : 2 * qsum =
        (B ∩ border g U).card + 2 * (C ∩ inside g U).card := by
      rw [hhalf, hdegree, hDBU, hinsideU]
    have htotal : Even (qsum + (P ∩ border g U).card) := by
      obtain ⟨k, hk⟩ := hCUeven
      rcases hBU with hzero | htwo
      · rw [hzero] at hqsum hPU
        refine ⟨k, ?_⟩
        omega
      · rw [htwo] at hqsum hPU
        refine ⟨k + 1, ?_⟩
        omega
    have hPinside : P ∩ inside g U = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro e he
      have heP := (mem_inter.mp he).1
      have heU := mem_inside.mp (mem_inter.mp he).2
      have heB := (mem_inter.mp (hPB heP)).2
      exact mem_border.mp heB (iff_of_true (hUA heU.1) (hUA heU.2))
    have hPdegree : ∑ v ∈ U, (P ∩ star g v).card = (P ∩ border g U).card := by
      have hp := CycleMidpoint.shore_degrees hl P U
      rw [hPinside] at hp
      simpa using hp
    have hzu : (∑ w, z w * u w) = ∑ w ∈ U, z w := by
      calc
        (∑ w, z w * u w) = ∑ w ∈ A, z w * u w := by
          symm
          apply sum_subset (subset_univ A)
          intro w _ hwA
          simp [z, hwA]
        _ = ∑ w ∈ U, z w := by
          change (∑ w ∈ A, z w * u w) = ∑ w ∈ A.filter (fun w => u w = 1), z w
          rw [sum_filter]
          apply sum_congr rfl
          intro w _
          generalize hu' : u w = a
          fin_cases a <;> simp [hu']
    rw [hzu]
    have hzsum : (∑ w ∈ U, z w) =
        ((qsum + (P ∩ border g U).card : ℕ) : ZMod 2) := by
      rw [sum_congr rfl (fun w hwU => if_pos (hUA hwU))]
      rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
      change (qsum : ZMod 2) +
        ((∑ w ∈ U, (P ∩ star g w).card : ℕ) : ZMod 2) = _
      rw [hPdegree, Nat.cast_add]
    rw [hzsum]
    exact ZMod.eq_zero_iff_even.mpr htotal
  obtain ⟨R, hRC, hmarks⟩ :=
    CycleMidpoint.exists_marked_subset (g := g) (C := C) z hcompatible
  refine ⟨R, by simpa [C] using hRC, ?_⟩
  intro v hvA
  change ((R ∪ P) ∩ star g v).card % 2 = ((D ∩ star g v).card / 2) % 2
  have hparity := hmarks.parity hl v
  rw [show z v = (((D ∩ star g v).card / 2 : ℕ) : ZMod 2) +
      ((P ∩ star g v).card : ZMod 2) by simp [z, hvA]] at hparity
  have hRP : Disjoint R P := by
    apply Finset.disjoint_left.mpr
    intro e heR heP
    have heI := (mem_inter.mp (hRC heR)).2
    have heB := (mem_inter.mp (hPB heP)).2
    have hends := mem_inside.mp heI
    exact mem_border.mp heB (iff_of_true hends.1 hends.2)
  have hset : (R ∪ P) ∩ star g v =
      (R ∩ star g v) ∪ (P ∩ star g v) := by
    ext e
    simp only [mem_inter, mem_union]
    tauto
  have hcast : (((R ∪ P) ∩ star g v).card : ZMod 2) =
      (((D ∩ star g v).card / 2 : ℕ) : ZMod 2) := by
    rw [hset, card_union_of_disjoint
      (hRP.mono inter_subset_left inter_subset_left), Nat.cast_add, hparity]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp hcast

#print axioms half_port

end
end RailBridge.Paired
