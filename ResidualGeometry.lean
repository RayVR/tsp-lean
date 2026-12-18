import TerminalSplits
import Mathlib.Tactic

/-!
# Geometry of two remaining splits

Two remaining laminar splits keep one pair together or isolate two terminal groups.
-/

namespace HalfCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def Together (A B S : Finset V) : Prop :=
  (A ⊆ S ∧ B ⊆ S) ∨ (Disjoint A S ∧ Disjoint B S)

def SeparatedTips (A B C : Finset V) (R : Multiset (Finset V)) : Prop :=
  ∃ S T : Finset V,
    large S ∧ large T ∧ A ⊆ S ∧ B ⊆ T ∧ Disjoint S T ∧
      Disjoint S C ∧ Disjoint T C ∧ R.card = 2 ∧
      ∀ a b, lengthSum R a b = across S a b + across T a b

private def Isolates (A B C S : Finset V) : Prop :=
  (A ⊆ S ∧ Disjoint B S ∧ Disjoint C S) ∨
    (Disjoint A S ∧ B ⊆ S ∧ C ⊆ S)

omit [Fintype V] [DecidableEq V] in
private theorem terminal_pattern (A B C S : Finset V)
    (hA : A ⊆ S ∨ Disjoint A S)
    (hB : B ⊆ S ∨ Disjoint B S)
    (hC : C ⊆ S ∨ Disjoint C S) :
    (Together A B S ∧ Together A C S ∧ Together B C S) ∨
      Isolates A B C S ∨ Isolates B A C S ∨ Isolates C A B S := by
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    simp [Together, Isolates, *]

omit [Fintype V] [DecidableEq V] in
private theorem isolates_together {A B C S : Finset V} :
    Isolates A B C S → Together B C S := by
  rintro (⟨_, hB, hC⟩ | ⟨_, hB, hC⟩)
  · exact Or.inr ⟨hB, hC⟩
  · exact Or.inl ⟨hB, hC⟩

private theorem large_compl_of_large {S : Finset V} (hS : large S) : large Sᶜ := by
  exact ⟨hS.2, by simpa using hS.1⟩

private theorem orient_isolate {A B C S : Finset V}
    (hS : large S) (h : Isolates A B C S) :
    ∃ X : Finset V,
      large X ∧ A ⊆ X ∧ Disjoint X B ∧ Disjoint X C ∧
        (X = S ∨ X = Sᶜ) ∧ ∀ a b, across X a b = across S a b := by
  rcases h with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
  · exact ⟨S, hS, hA, hB.symm, hC.symm, Or.inl rfl, fun _ _ => rfl⟩
  · refine ⟨Sᶜ, large_compl_of_large hS, ?_, ?_, ?_, Or.inr rfl, ?_⟩
    · intro a ha
      simp only [mem_compl]
      exact fun haS => Finset.disjoint_left.mp hA ha haS
    · exact Finset.disjoint_left.mpr fun x hx hB' => Finset.mem_compl.mp hx (hB hB')
    · exact Finset.disjoint_left.mpr fun x hx hC' => Finset.mem_compl.mp hx (hC hC')
    · exact fun a b => across_compl S a b

private theorem mem_of_disjoint_compl {A S : Finset V}
    (h : Disjoint A Sᶜ) {a : V} (ha : a ∈ A) : a ∈ S := by
  by_contra haS
  exact Finset.disjoint_left.mp h ha (by simpa using haS)

private theorem oriented_disjoint
    {A B C S T X Y : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAX : A ⊆ X) (hXB : Disjoint X B) (hXC : Disjoint X C)
    (hBY : B ⊆ Y) (hYA : Disjoint Y A) (hYC : Disjoint Y C)
    (hXS : X = S ∨ X = Sᶜ) (hYT : Y = T ∨ Y = Tᶜ)
    (hl : Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) :
    Disjoint X Y := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  rcases hXS with rfl | rfl <;> rcases hYT with rfl | rfl
  · rcases hl with h | h | h
    · exact h
    · exact (Finset.disjoint_left.mp hYA (h (hAX ha)) ha).elim
    · exact (Finset.disjoint_left.mp hXB (h (hBY hb)) hb).elim
  · rcases hl with h | h | h
    · have haT : a ∈ T := mem_of_disjoint_compl hYA.symm ha
      exact (Finset.disjoint_left.mp h (hAX ha) haT).elim
    · exact Finset.disjoint_left.mpr fun x hxS hxTc =>
        Finset.mem_compl.mp hxTc (h hxS)
    · have hcT : c ∈ T := mem_of_disjoint_compl hYC.symm hc
      exact (Finset.disjoint_left.mp hXC (h hcT) hc).elim
  · rcases hl with h | h | h
    · have hbS : b ∈ S := mem_of_disjoint_compl hXB.symm hb
      exact (Finset.disjoint_left.mp h hbS (hBY hb)).elim
    · have hcS : c ∈ S := mem_of_disjoint_compl hXC.symm hc
      exact (Finset.disjoint_left.mp hYC (h hcS) hc).elim
    · exact Finset.disjoint_left.mpr fun x hxSc hxT =>
        Finset.mem_compl.mp hxSc (h hxT)
  · rcases hl with h | h | h
    · have hcS : c ∈ S := mem_of_disjoint_compl hXC.symm hc
      have hcT : c ∈ T := mem_of_disjoint_compl hYC.symm hc
      exact (Finset.disjoint_left.mp h hcS hcT).elim
    · have hbS : b ∈ S := mem_of_disjoint_compl hXB.symm hb
      have hbT : b ∉ T := Finset.mem_compl.mp (hBY hb)
      exact (hbT (h hbS)).elim
    · have haT : a ∈ T := mem_of_disjoint_compl hYA.symm ha
      have haS : a ∉ S := Finset.mem_compl.mp (hAX ha)
      exact (haS (h haT)).elim

private theorem separated_of_isolates
    {A B C S T : Finset V} {R : Multiset (Finset V)}
    (hR : R = {S, T}) (ha : large A) (hb : large B) (hc : large C)
    (hS : large S) (hT : large T)
    (hSI : Isolates A B C S) (hTI : Isolates B A C T)
    (hl : Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) :
    SeparatedTips A B C R := by
  obtain ⟨X, hXlarge, hAX, hXB, hXC, hXS, hXacross⟩ := orient_isolate hS hSI
  obtain ⟨Y, hYlarge, hBY, hYA, hYC, hYT, hYacross⟩ := orient_isolate hT hTI
  have ha' : A.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) ha.1)
  have hb' : B.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hb.1)
  have hc' : C.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc.1)
  have hXY := oriented_disjoint ha' hb' hc'
    hAX hXB hXC hBY hYA hYC hXS hYT hl
  refine ⟨X, Y, hXlarge, hYlarge, hAX, hBY, hXY, hXC, hYC, ?_, ?_⟩
  · simp [hR]
  · intro a b
    simp only [hR, lengthSum, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_zero, Multiset.sum_zero, add_zero]
    rw [hXacross, hYacross]
    simp

omit [Fintype V] [DecidableEq V] in
private theorem isolates_other_swap {A B C S : Finset V} :
    Isolates A B C S ↔ Isolates A C B S := by
  simp only [Isolates]
  aesop

private theorem SeparatedTips.swap {A B C : Finset V} {R : Multiset (Finset V)}
    (h : SeparatedTips A B C R) : SeparatedTips B A C R := by
  obtain ⟨S, T, hS, hT, hAS, hBT, hST, hSC, hTC, hcard, hlen⟩ := h
  refine ⟨T, S, hT, hS, hBT, hAS, hST.symm, hTC, hSC, hcard, ?_⟩
  intro a b
  rw [hlen]
  omega

omit [Fintype V] [DecidableEq V] in
private theorem together_on_pair {A B S T : Finset V} :
    (∀ X ∈ ({S, T} : Multiset (Finset V)), Together A B X) ↔
      Together A B S ∧ Together A B T := by
  simp

/-- Two remaining splits keep one pair together or isolate two terminal groups. -/
theorem residual_geometry
    (A B C : Finset V) (R : Multiset (Finset V))
    (ha : large A) (hb : large B) (hc : large C)
    (hr : ∀ S ∈ R, large S)
    (ht : ∀ S ∈ R, (A ⊆ S ∨ Disjoint A S) ∧
      (B ⊆ S ∨ Disjoint B S) ∧ (C ⊆ S ∨ Disjoint C S))
    (hl : ∀ S ∈ R, ∀ T ∈ R, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hm : R.card ≤ 2) :
    (∀ S ∈ R, Together A B S) ∨ (∀ S ∈ R, Together A C S) ∨
      (∀ S ∈ R, Together B C S) ∨ SeparatedTips A B C R ∨
      SeparatedTips A C B R ∨ SeparatedTips B C A R := by
  have hcard : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hcard with hzero | hone | htwo
  · have hR : R = 0 := Multiset.card_eq_zero.mp hzero
    left
    simp [hR]
  · obtain ⟨S, hR⟩ := Multiset.card_eq_one.mp hone
    have hterm := ht S (by simp [hR])
    rcases terminal_pattern A B C S hterm.1 hterm.2.1 hterm.2.2 with hall | hA | hB | hC
    · exact Or.inl (by simpa [hR] using hall.1)
    · exact Or.inr (Or.inr (Or.inl (by simpa [hR] using isolates_together hA)))
    · exact Or.inr (Or.inl (by simpa [hR] using isolates_together hB))
    · exact Or.inl (by simpa [hR] using isolates_together hC)
  · obtain ⟨S, T, hR⟩ := Multiset.card_eq_two.mp htwo
    have htermS := ht S (by simp [hR])
    have htermT := ht T (by simp [hR])
    have hpatS := terminal_pattern A B C S htermS.1 htermS.2.1 htermS.2.2
    have hpatT := terminal_pattern A B C T htermT.1 htermT.2.1 htermT.2.2
    have hSlarge := hr S (by simp [hR])
    have hTlarge := hr T (by simp [hR])
    have hlam := hl S (by simp [hR]) T (by simp [hR])
    by_cases hAB : Together A B S ∧ Together A B T
    · exact Or.inl (by simpa [hR] using together_on_pair.mpr hAB)
    by_cases hAC : Together A C S ∧ Together A C T
    · exact Or.inr (Or.inl (by simpa [hR] using together_on_pair.mpr hAC))
    by_cases hBC : Together B C S ∧ Together B C T
    · exact Or.inr (Or.inr (Or.inl (by simpa [hR] using together_on_pair.mpr hBC)))
    rcases hpatS with hallS | hSI | hSI | hSI
    · rcases hpatT with hallT | hTI | hTI | hTI
      · exact (hAB ⟨hallS.1, hallT.1⟩).elim
      · exact (hBC ⟨hallS.2.2, isolates_together hTI⟩).elim
      · exact (hAC ⟨hallS.2.1, isolates_together hTI⟩).elim
      · exact (hAB ⟨hallS.1, isolates_together hTI⟩).elim
    · rcases hpatT with hallT | hTI | hTI | hTI
      · exact (hBC ⟨isolates_together hSI, hallT.2.2⟩).elim
      · exact (hBC ⟨isolates_together hSI, isolates_together hTI⟩).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (separated_of_isolates hR ha hb hc hSlarge hTlarge hSI hTI hlam))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (separated_of_isolates hR ha hc hb hSlarge hTlarge
            (isolates_other_swap.mp hSI) hTI hlam)))))
    · rcases hpatT with hallT | hTI | hTI | hTI
      · exact (hAC ⟨isolates_together hSI, hallT.2.1⟩).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (separated_of_isolates hR hb ha hc hSlarge hTlarge hSI hTI hlam).swap)))
      · exact (hAC ⟨isolates_together hSI, isolates_together hTI⟩).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (separated_of_isolates hR hb hc ha hSlarge hTlarge
            (isolates_other_swap.mp hSI) (isolates_other_swap.mp hTI) hlam)))))
    · rcases hpatT with hallT | hTI | hTI | hTI
      · exact (hAB ⟨isolates_together hSI, hallT.1⟩).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (separated_of_isolates hR hc ha hb hSlarge hTlarge hSI
            (isolates_other_swap.mp hTI) hlam).swap))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (separated_of_isolates hR hc hb ha hSlarge hTlarge
            (isolates_other_swap.mp hSI) (isolates_other_swap.mp hTI) hlam).swap))))
      · exact (hAB ⟨isolates_together hSI, isolates_together hTI⟩).elim

#print axioms residual_geometry

end
end HalfCuts
