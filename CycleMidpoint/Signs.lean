import CycleMidpoint.Arcs
import FirstTour

/-!
# Short cycle signs

A short even cycle, or two short odd cycles with one common vertex, gives a
balanced perturbation. The two signs differ by at most two edges on each cut.
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Binary RailBridge.Uniform RailBridge.Paired
open scoped BigOperators

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {C D A B : Finset E} {v r : V}

/-- The exact graph conclusion used by the midpoint translation. -/
def HasChange (g : E → V × V) (r : V) : Prop :=
  ∃ A B : Finset E,
    Disjoint A B ∧ A.Nonempty ∧ Disjoint (A ∪ B) (star g r) ∧
    (∀ v, (A ∩ star g v).card = (B ∩ star g v).card) ∧
    ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card →
      4 + (A ∩ border g U).card ≤ (border g U).card + (B ∩ border g U).card ∧
      4 + (B ∩ border g U).card ≤ (border g U).card + (A ∩ border g U).card

/-- An edge subset has the specified odd-degree vertices. -/
def HasMarks (g : E → V × V) (A : Finset E) (z : V → ZMod 2) : Prop :=
  ∀ f : V → ZMod 2,
    (∑ e ∈ A, (f (g e).1 + f (g e).2)) = ∑ w, z w * f w

private theorem HasMarks.parity (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : HasMarks g A z) (w : V) :
    ((A ∩ star g w).card : ZMod 2) = z w := by
  have hz : (∑ t, z t * if t = w then 1 else 0) = z w := by simp
  rw [← hz, ← h (fun t => if t = w then 1 else 0)]
  simp only [Paired.star, inter_filter, inter_univ, ← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  by_cases h₁ : (g e).1 = w
  · by_cases h₂ : (g e).2 = w
    · exact (hl e (h₁.trans h₂.symm)).elim
    · simp [h₁, h₂]
  · by_cases h₂ : (g e).2 = w <;> simp [h₁, h₂]

omit [DecidableEq V] in
private theorem exists_marked_subset (z : V → ZMod 2)
    (hz : ∀ u, (∀ e ∈ C, Binary.diff g u e = 0) → ∑ w, z w * u w = 0) :
    ∃ A ⊆ C, HasMarks g A z := by
  obtain ⟨x, hx, hmark⟩ := marked_boundary (g := g) Cᶜ z (by
    intro u hu
    apply hz u
    intro e he
    exact hu e (by simpa using he))
  refine ⟨selected x, ?_, ?_⟩
  · intro e he
    exact by_contra fun h => (mem_filter.mp he).2 (hx e (mem_compl.mpr h))
  · intro f
    rw [← hmark f, selected, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    generalize x e = a
    fin_cases a <;> simp [Binary.diff, CharTwo.sub_eq_add]

private theorem even_marks_compatible (hc : Circuit g C)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (heven : Even C.card) :
    ∀ u, (∀ e ∈ C, Binary.diff g u e = 0) →
      ∑ w, (if w ∈ vertices g C then (1 : ZMod 2) else 0) * u w = 0 := by
  intro u hu
  obtain ⟨e, he⟩ := hc.ne
  have hconst : ∀ w ∈ vertices g C, u w = u (g e).1 := by
    intro w hw
    apply hc.constant u _ hw (ends_mem (g := g) he).1
    intro d hd
    exact sub_eq_zero.mp (hu d hd)
  simp only [ite_mul, one_mul, zero_mul, sum_ite, sum_const_zero, add_zero]
  have hfilter : (Finset.univ.filter fun x => x ∈ vertices g C) = vertices g C := by
    ext
    simp
  rw [hfilter]
  rw [sum_congr rfl (fun w hw => hconst w hw)]
  rw [sum_const, nsmul_eq_mul, ← hc.card hl]
  exact mul_eq_zero_of_left
    ((ZMod.natCast_zmod_eq_zero_iff_dvd C.card 2).mpr (even_iff_two_dvd.mp heven)) _

omit [Fintype V] in
private theorem degree_zero_of_not_vertex (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : w ∉ vertices g C) : (C ∩ star g w).card = 0 := by
  rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
  exact fun hn => hw ((vertex_iff hl).mpr hn)

omit [Fintype V] in
private theorem rest_degree_eq (hAC : A ⊆ C) (w : V) :
    ((C \ A) ∩ star g w).card = (C ∩ star g w).card - (A ∩ star g w).card := by
  have hset : (C \ A) ∩ star g w = (C ∩ star g w) \ (A ∩ star g w) := by
    ext e
    simp only [mem_inter, mem_sdiff]
    aesop
  rw [hset, card_sdiff (inter_subset_inter hAC (Subset.refl _))]

/-- Split an even circuit into two alternating signs. -/
theorem even_circuit_signs (hc : Circuit g C) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (heven : Even C.card) :
    ∃ A B : Finset E, Disjoint A B ∧ A.Nonempty ∧ A ∪ B = C ∧
      ∀ w, (A ∩ star g w).card = (B ∩ star g w).card := by
  let z : V → ZMod 2 := fun w => if w ∈ vertices g C then 1 else 0
  obtain ⟨A, hAC, hmarks⟩ := exists_marked_subset (g := g) (C := C) z
    (even_marks_compatible hc hl heven)
  have hAdeg : ∀ w, (A ∩ star g w).card = if w ∈ vertices g C then 1 else 0 := by
    intro w
    by_cases hw : w ∈ vertices g C
    · have hp := hmarks.parity hl w
      have hle := card_le_card (inter_subset_inter hAC (Subset.refl (star g w)))
      rw [hc.degree hl hw] at hle
      simp [z, hw] at hp ⊢
      have hn0 : (A ∩ star g w).card ≠ 0 := by
        intro hz
        rw [hz] at hp
        norm_num at hp
      have hn2 : (A ∩ star g w).card ≠ 2 := by
        intro hz
        rw [hz, show ((2 : ℕ) : ZMod 2) = 0 by decide] at hp
        exact zero_ne_one hp
      omega
    · have hzero := degree_zero_of_not_vertex (g := g) (C := C) hl hw
      have hle := card_le_card (inter_subset_inter hAC (Subset.refl (star g w)))
      rw [hzero] at hle
      rw [if_neg hw]
      exact Nat.eq_zero_of_le_zero hle
  have hAne : A.Nonempty := by
    obtain ⟨e, he⟩ := hc.ne
    let w := (g e).1
    have hw : w ∈ vertices g C := (ends_mem (g := g) he).1
    have hp := hAdeg w
    rw [if_pos hw] at hp
    have hn : (A ∩ star g w).Nonempty := card_pos.mp (by omega)
    exact hn.mono inter_subset_left
  refine ⟨A, C \ A, disjoint_sdiff, hAne, union_sdiff_of_subset hAC, fun w => ?_⟩
  rw [rest_degree_eq hAC]
  by_cases hw : w ∈ vertices g C
  · rw [hc.degree hl hw, hAdeg, if_pos hw]
  · rw [degree_zero_of_not_vertex (g := g) (C := C) hl hw, hAdeg, if_neg hw]

omit [Fintype V] in
private theorem balanced_cards (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hu : A ∪ B = C)
    (hbal : ∀ w, (A ∩ star g w).card = (B ∩ star g w).card) :
    A.card = B.card := by
  have hA := sum_degrees (g := g) hl A
  have hB := sum_degrees (g := g) hl B
  have hsubA : vertices g A ⊆ vertices g C := by
    apply vertices_mono (g := g)
    intro e he
    rw [← hu]
    exact mem_union_left B he
  have hsubB : vertices g B ⊆ vertices g C := by
    apply vertices_mono (g := g)
    intro e he
    rw [← hu]
    exact mem_union_right A he
  have hsumA : ∑ w ∈ vertices g C, (A ∩ star g w).card = 2 * A.card := by
    rw [← hA]
    symm
    apply sum_subset hsubA
    intro w _ hw
    rw [card_eq_zero]
    apply not_nonempty_iff_eq_empty.mp
    intro hn
    exact hw ((vertex_iff hl).mpr hn)
  have hsumB : ∑ w ∈ vertices g C, (B ∩ star g w).card = 2 * B.card := by
    rw [← hB]
    symm
    apply sum_subset hsubB
    intro w _ hw
    rw [card_eq_zero]
    apply not_nonempty_iff_eq_empty.mp
    intro hn
    exact hw ((vertex_iff hl).mpr hn)
  rw [sum_congr rfl (fun w _ => hbal w), hsumB] at hsumA
  omega

private theorem short_balanced_change
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hc : EvenState g C)
    (hd : Disjoint A B) (hA : A.Nonempty) (hu : A ∪ B = C)
    (hbal : ∀ w, (A ∩ star g w).card = (B ∩ star g w).card)
    (hshort : C.card ≤ 6) (hroot : Disjoint C (star g r))
    (hSix : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card) :
    HasChange g r := by
  have hcards := balanced_cards (g := g) hl hu hbal
  have hCcard : C.card = A.card + B.card := by
    rw [← hu, card_union_of_disjoint hd]
  have hsmallA : A.card ≤ 3 := by omega
  have hsmallB : B.card ≤ 3 := by omega
  refine ⟨A, B, hd, hA, ?_, hbal, ?_⟩
  · rwa [hu]
  · intro U hU hUc
    have hEven : Even ((A ∩ border g U).card + (B ∩ border g U).card) := by
      have he := even_inter_border hc U
      rw [← hu, union_inter_distrib_right, card_union_of_disjoint
        ((hd.mono_left inter_subset_left).mono_right inter_subset_left)] at he
      exact he
    obtain ⟨k, hk⟩ := hEven
    have hAbound := card_le_card (inter_subset_left : A ∩ border g U ⊆ A)
    have hBbound := card_le_card (inter_subset_left : B ∩ border g U ⊆ B)
    have hborder := hSix U hU hUc
    constructor <;> omega

/-- A short even circuit gives a balanced rooted change. -/
theorem change_of_short_even_circuit
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hSix : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card)
    (hc : Circuit g C) (heven : Even C.card) (hshort : C.card ≤ 6)
    (hroot : Disjoint C (star g r)) : HasChange g r := by
  obtain ⟨A, B, hd, hA, hu, hbal⟩ := even_circuit_signs hc hl heven
  exact short_balanced_change hl hc.even hd hA hu hbal hshort hroot hSix

private theorem odd_marks_compatible (hc : Circuit g C)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hv : v ∈ vertices g C)
    (hodd : Odd C.card) :
    ∀ u, (∀ e ∈ C, Binary.diff g u e = 0) →
      ∑ w, (if w ∈ vertices g C ∧ w ≠ v then (1 : ZMod 2) else 0) * u w = 0 := by
  intro u hu
  obtain ⟨e, he⟩ := hc.ne
  have hconst : ∀ w ∈ vertices g C, u w = u (g e).1 := by
    intro w hw
    apply hc.constant u _ hw (ends_mem (g := g) he).1
    intro d hd
    exact sub_eq_zero.mp (hu d hd)
  simp only [ite_mul, one_mul, zero_mul, sum_ite, sum_const_zero, add_zero]
  have hfilter : (Finset.univ.filter fun w => w ∈ vertices g C ∧ w ≠ v) =
      (vertices g C).erase v := by
    ext
    simp [and_comm]
  rw [hfilter, sum_congr rfl (fun w hw => hconst w (mem_of_mem_erase hw))]
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hv, ← hc.card hl]
  obtain ⟨k, hk⟩ := hodd
  have heven : Even (C.card - 1) := ⟨k, by omega⟩
  exact mul_eq_zero_of_left
    ((ZMod.natCast_zmod_eq_zero_iff_dvd (C.card - 1) 2).mpr
      (even_iff_two_dvd.mp heven)) _

/-- Split an odd circuit with the low sign absent at the selected vertex. -/
theorem odd_circuit_signs (hc : Circuit g C) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hv : v ∈ vertices g C) (hodd : Odd C.card) :
    ∃ L H : Finset E, Disjoint L H ∧ L.Nonempty ∧ L ∪ H = C ∧
      ∀ w, (H ∩ star g w).card =
        (L ∩ star g w).card + if w = v then 2 else 0 := by
  let z : V → ZMod 2 := fun w =>
    if w ∈ vertices g C ∧ w ≠ v then 1 else 0
  obtain ⟨A, hAC, hmarks⟩ := exists_marked_subset (g := g) (C := C) z
    (odd_marks_compatible hc hl hv hodd)
  have hAaway : ∀ w, w ≠ v →
      (A ∩ star g w).card = if w ∈ vertices g C then 1 else 0 := by
    intro w hwv
    by_cases hw : w ∈ vertices g C
    · have hp := hmarks.parity hl w
      have hle := card_le_card (inter_subset_inter hAC (Subset.refl (star g w)))
      rw [hc.degree hl hw] at hle
      simp [z, hw, hwv] at hp ⊢
      have hn0 : (A ∩ star g w).card ≠ 0 := by
        intro hz
        rw [hz] at hp
        norm_num at hp
      have hn2 : (A ∩ star g w).card ≠ 2 := by
        intro hz
        rw [hz, show ((2 : ℕ) : ZMod 2) = 0 by decide] at hp
        exact zero_ne_one hp
      omega
    · have hzero := degree_zero_of_not_vertex (g := g) (C := C) hl hw
      have hle := card_le_card (inter_subset_inter hAC (Subset.refl (star g w)))
      rw [hzero] at hle
      rw [if_neg hw]
      exact Nat.eq_zero_of_le_zero hle
  have hAv_le : (A ∩ star g v).card ≤ 2 := by
    have hle := card_le_card (inter_subset_inter hAC (Subset.refl (star g v)))
    rwa [hc.degree hl hv] at hle
  have hAv_even : Even (A ∩ star g v).card := by
    have hp := hmarks.parity hl v
    simp [z] at hp
    exact even_iff_two_dvd.mpr ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mp hp)
  have hAv : (A ∩ star g v).card = 0 ∨ (A ∩ star g v).card = 2 := by
    obtain ⟨k, hk⟩ := hAv_even
    omega
  have low_nonempty (L : Finset E) (hLC : L ⊆ C)
      (hLaway : ∀ w, w ≠ v →
        (L ∩ star g w).card = if w ∈ vertices g C then 1 else 0) : L.Nonempty := by
    obtain ⟨d, hd⟩ := (vertex_iff hl).mp hv
    have hdC := (mem_inter.mp hd).1
    have hdv := (mem_inter.mp hd).2
    have hends := ends_mem (g := g) hdC
    have hw : ∃ w ∈ vertices g C, w ≠ v := by
      rcases (star_iff hl).mp hdv with h | h
      · exact ⟨(g d).2, hends.2, fun heq => hl d (h.trans heq.symm)⟩
      · exact ⟨(g d).1, hends.1, fun heq => hl d (heq.trans h.symm)⟩
    obtain ⟨w, hwC, hwv⟩ := hw
    have hp := hLaway w hwv
    rw [if_pos hwC] at hp
    exact (card_pos.mp (by omega : 0 < (L ∩ star g w).card)).mono inter_subset_left
  rcases hAv with hAv | hAv
  · refine ⟨A, C \ A, disjoint_sdiff, low_nonempty A hAC hAaway,
      union_sdiff_of_subset hAC, fun w => ?_⟩
    rw [rest_degree_eq hAC]
    by_cases hwv : w = v
    · subst w
      rw [hc.degree hl hv, hAv]
      simp
    · by_cases hw : w ∈ vertices g C
      · rw [hc.degree hl hw, hAaway w hwv, if_pos hw, if_neg hwv]
      · rw [degree_zero_of_not_vertex (g := g) (C := C) hl hw,
          hAaway w hwv, if_neg hw, if_neg hwv]
  · let L := C \ A
    have hLC : L ⊆ C := sdiff_subset
    have hLaway : ∀ w, w ≠ v →
        (L ∩ star g w).card = if w ∈ vertices g C then 1 else 0 := by
      intro w hwv
      rw [rest_degree_eq hAC]
      by_cases hw : w ∈ vertices g C
      · rw [hc.degree hl hw, hAaway w hwv, if_pos hw]
      · rw [degree_zero_of_not_vertex (g := g) (C := C) hl hw,
          hAaway w hwv, if_neg hw]
    refine ⟨L, A, sdiff_disjoint, low_nonempty L hLC hLaway, ?_, fun w => ?_⟩
    · exact sdiff_union_of_subset hAC
    · by_cases hwv : w = v
      · subst w
        rw [hAv, rest_degree_eq hAC, hc.degree hl hv, hAv]
        simp
      · rw [hAaway w hwv, hLaway w hwv, if_neg hwv, add_zero]

/-- Two short odd circuits with one common vertex give a balanced rooted change. -/
theorem change_of_two_short_odd_circuits
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hSix : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card)
    (hc : Circuit g C) (hd : Circuit g D) (hCD : Disjoint C D)
    (hvC : v ∈ vertices g C) (hvD : v ∈ vertices g D)
    (hoddC : Odd C.card) (hoddD : Odd D.card)
    (hshort : C.card + D.card ≤ 6)
    (hroot : Disjoint (C ∪ D) (star g r)) : HasChange g r := by
  obtain ⟨LC, HC, hCDeg, hLC, hCU, hCbal⟩ := odd_circuit_signs hc hl hvC hoddC
  obtain ⟨LD, HD, hDDeg, hLD, hDU, hDbal⟩ := odd_circuit_signs hd hl hvD hoddD
  have hcross (X Y : Finset E) (hX : X ⊆ C) (hY : Y ⊆ D) : Disjoint X Y :=
    hCD.mono hX hY
  have hLCsub : LC ⊆ C := by rw [← hCU]; exact subset_union_left
  have hHCsub : HC ⊆ C := by rw [← hCU]; exact subset_union_right
  have hLDsub : LD ⊆ D := by rw [← hDU]; exact subset_union_left
  have hHDsub : HD ⊆ D := by rw [← hDU]; exact subset_union_right
  let A := LC ∪ HD
  let B := HC ∪ LD
  have hAB : Disjoint A B := by
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨hCDeg, hcross LC LD hLCsub hLDsub⟩,
      disjoint_union_right.mpr ⟨(hcross HC HD hHCsub hHDsub).symm, hDDeg.symm⟩⟩
  have hAU : A ∪ B = C ∪ D := by
    unfold A B
    rw [← hCU, ← hDU]
    ac_rfl
  have hAne : A.Nonempty := hLC.mono subset_union_left
  have hbal : ∀ w, (A ∩ star g w).card = (B ∩ star g w).card := by
    intro w
    have hAcard : (A ∩ star g w).card =
        (LC ∩ star g w).card + (HD ∩ star g w).card := by
      unfold A
      rw [union_inter_distrib_right, card_union_of_disjoint
        ((hcross LC HD hLCsub hHDsub).mono
          (inter_subset_left) (inter_subset_left))]
    have hBcard : (B ∩ star g w).card =
        (HC ∩ star g w).card + (LD ∩ star g w).card := by
      unfold B
      rw [union_inter_distrib_right, card_union_of_disjoint
        ((hcross HC LD hHCsub hLDsub).mono
          (inter_subset_left) (inter_subset_left))]
    rw [hAcard, hBcard, hCbal w, hDbal w]
    omega
  have heven := union_even hc.even hd.even hCD
  have hcard : (C ∪ D).card ≤ 6 := by
    rw [card_union_of_disjoint hCD]
    exact hshort
  exact short_balanced_change hl heven hAB hAne hAU hbal hcard hroot hSix

#print axioms even_circuit_signs
#print axioms odd_circuit_signs
#print axioms change_of_short_even_circuit
#print axioms change_of_two_short_odd_circuits

end
end CycleMidpoint
