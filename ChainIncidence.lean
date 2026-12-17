import CliqueTrees
import ChainPrice

/-!
# Incidence tree of a clique chain
-/

namespace CliqueChain

open Finset FractionalCuts

noncomputable section

/-- The handles in the chain. -/
def handles (h : ℕ) : Finset (Finset (City h)) :=
  univ.image (handle (h := h))

/-- The teeth in the chain. -/
def teeth (h : ℕ) : Finset (Finset (City h)) :=
  univ.image (tooth (h := h))

theorem handle_injective {h : ℕ} : Function.Injective (handle (h := h)) := by
  intro i j hij
  have hm : (Sum.inl (i, 0) : City h) ∈ handle j := hij ▸ by simp [handle]
  have hji : j = i := by simpa [handle] using hm
  exact hji.symm

theorem tooth_injective {h : ℕ} : Function.Injective (tooth (h := h)) := by
  intro s t hst
  have hm : (Sum.inr s : City h) ∈ tooth t := hst ▸ by simp [tooth, label]
  simpa [tooth, label] using hm

theorem handles_card (h : ℕ) : (handles h).card = h := by
  rw [handles, card_image_of_injective _ handle_injective]
  simp

theorem teeth_card (h : ℕ) : (teeth h).card = 2 * h + 1 := by
  rw [teeth, card_image_of_injective _ tooth_injective]
  simp [Tooth]
  omega

private theorem handle_disjoint {h : ℕ} {i j : Fin h} (hij : i ≠ j) :
    Disjoint (handle i) (handle j) := by
  rw [disjoint_left]
  intro v hvi hvj
  rcases v with ⟨k, a⟩ | t
  · simp [handle] at hvi hvj
    exact hij (hvi.trans hvj.symm)
  · simp [handle] at hvi

private theorem tooth_disjoint {h : ℕ} {s t : Tooth h} (hst : s ≠ t) :
    Disjoint (tooth s) (tooth t) := by
  rw [disjoint_left]
  intro v hvs hvt
  simp [tooth] at hvs hvt
  exact hst (hvs.symm.trans hvt)

private theorem handle_tooth_meet {h : ℕ} (i : Fin h) (a : Fin 3) :
    (handle i ∩ tooth (port i a)).Nonempty := by
  refine ⟨Sum.inl (i, a), ?_⟩
  simp [handle, tooth, label]

private theorem exists_port {h : ℕ} (hh : 1 ≤ h) (t : Tooth h) :
    ∃ i : Fin h, ∃ a : Fin 3, port i a = t := by
  rcases t with i | j
  · exact ⟨i, 1, by simp [port]⟩
  · by_cases hj : j = 0
    · subst j
      let i : Fin h := ⟨0, hh⟩
      exact ⟨i, 0, by simp [i, port]⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      exact ⟨i, 2, by simp [port]⟩

private theorem hits_teeth_handle {h : ℕ} (i : Fin h) :
    hits (teeth h) (handle i) = univ.image (fun a : Fin 3 ↦ tooth (port i a)) := by
  ext A
  constructor
  · intro hA
    obtain ⟨hAt, hmeet⟩ := mem_filter.mp hA
    obtain ⟨t, _, rfl⟩ := mem_image.mp hAt
    let v := Classical.choice hmeet.to_subtype
    have hv := v.property
    have hvi := (mem_inter.mp hv).1
    have hvt := (mem_inter.mp hv).2
    unfold handle at hvi
    obtain ⟨a, _, hva⟩ := mem_image.mp hvi
    rw [← hva] at hvt
    have hport : port i a = t := by simpa [tooth, label] using hvt
    subst t
    exact mem_image.mpr ⟨a, mem_univ _, rfl⟩
  · intro hA
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    apply mem_filter.mpr
    refine ⟨?_, handle_tooth_meet i a⟩
    exact mem_image.mpr ⟨port i a, mem_univ _, rfl⟩

private theorem hits_teeth_handle_card {h : ℕ} (i : Fin h) :
    (hits (teeth h) (handle i)).card = 3 := by
  rw [hits_teeth_handle, card_image_of_injective]
  · simp
  · exact tooth_injective.comp (port_injective i)

private theorem common_boundary {n : ℕ} (i : Fin n) :
    tooth (port i.castSucc 2) = tooth (port i.succ 0) := by
  congr 1

/-- The handles and teeth of a positive chain form a clique tree. -/
theorem incidence {h : ℕ} (hh : 1 ≤ h) :
    CliqueTree (handles h) (teeth h) := by
  have hh0 : h ≠ 0 := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh0
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact univ_nonempty.image _
  · intro A hA B hB hAB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    apply handle_disjoint
    intro hij
    subst j
    exact hAB rfl
  · intro A hA B hB hAB
    obtain ⟨s, _, rfl⟩ := mem_image.mp hA
    obtain ⟨t, _, rfl⟩ := mem_image.mp hB
    apply tooth_disjoint
    intro hst
    subst t
    exact hAB rfl
  · intro A hA
    obtain ⟨t, _, rfl⟩ := mem_image.mp hA
    refine ⟨Sum.inr t, ?_⟩
    apply mem_inter.mpr
    refine ⟨by simp [tooth, label], mem_compl.mpr ?_⟩
    intro hm
    obtain ⟨H, hHF, htH⟩ := mem_biUnion.mp hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hHF
    simp [handle] at htH
  · intro A hA
    obtain ⟨t, _, rfl⟩ := mem_image.mp hA
    obtain ⟨i, a, hport⟩ := exists_port hh t
    refine ⟨handle i, ?_⟩
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, ?_⟩
    rw [← hport]
    simpa [inter_comm] using handle_tooth_meet i a
  · intro H hH
    obtain ⟨i, _, rfl⟩ := mem_image.mp hH
    rw [hits_teeth_handle_card]
    exact ⟨by decide, by decide⟩
  · have hsum : (∑ H ∈ handles (n + 1), (hits (teeth (n + 1)) H).card) =
        3 * (n + 1) := by
      calc
        _ = ∑ _H ∈ handles (n + 1), 3 := by
          apply sum_congr rfl
          intro H hH
          obtain ⟨i, _, rfl⟩ := mem_image.mp hH
          exact hits_teeth_handle_card i
        _ = 3 * (n + 1) := by simp [handles_card, Nat.mul_comm]
    rw [hsum, handles_card, teeth_card]
    omega
  · intro f g hedge H hHF A hAG
    obtain ⟨j, _, rfl⟩ := mem_image.mp hHF
    obtain ⟨t, _, rfl⟩ := mem_image.mp hAG
    have hconst : ∀ i : Fin (n + 1), f (handle i) = f (handle 0) := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i hi =>
        have hleft := hedge (handle i.castSucc)
          (mem_image.mpr ⟨i.castSucc, mem_univ _, rfl⟩)
          (tooth (port i.castSucc 2))
          (mem_image.mpr ⟨port i.castSucc 2, mem_univ _, rfl⟩)
          (handle_tooth_meet i.castSucc 2)
        have hright := hedge (handle i.succ)
          (mem_image.mpr ⟨i.succ, mem_univ _, rfl⟩)
          (tooth (port i.succ 0))
          (mem_image.mpr ⟨port i.succ 0, mem_univ _, rfl⟩)
          (handle_tooth_meet i.succ 0)
        rw [common_boundary i] at hleft
        exact hright.trans (hleft.symm.trans hi)
    obtain ⟨i, a, hport⟩ := exists_port hh t
    have hmeet : (handle i ∩ tooth t).Nonempty := by
      rw [← hport]
      exact handle_tooth_meet i a
    have hlink := hedge (handle i) (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
      (tooth t) (mem_image.mpr ⟨t, mem_univ _, rfl⟩) hmeet
    exact (hconst j).trans ((hconst i).symm.trans hlink)

#print axioms handles_card
#print axioms teeth_card
#print axioms incidence

end

end CliqueChain
