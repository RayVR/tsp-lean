import PartitionCuts
import CliqueTrees

namespace FractionalCuts

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def cliquePieces (F : Finset (Finset V)) (A : Finset V) : Finset (Finset V) :=
  insert (A ∩ (covered F)ᶜ) ((hits F A).image fun H => A ∩ H)

theorem CliqueTree.pieces_spec {F G : Finset (Finset V)} (h : CliqueTree F G)
    (A : Finset V) (ha : A ∈ G) :
    Separated (cliquePieces F A) ∧
      (∀ P ∈ cliquePieces F A, P.Nonempty) ∧
      covered (cliquePieces F A) = A ∧
      (cliquePieces F A).card = (hits F A).card + 1 := by
  classical
  have houter : (A ∩ (covered F)ᶜ).Nonempty := h.outer A ha
  have hhit (H : Finset V) (hH : H ∈ hits F A) :
      H ∈ F ∧ (A ∩ H).Nonempty := by
    simpa [hits] using hH
  have houter_disjoint (H : Finset V) (hH : H ∈ hits F A) :
      Disjoint (A ∩ (covered F)ᶜ) (A ∩ H) := by
    rw [disjoint_left]
    intro x hxout hxAH
    have hxnot : x ∉ covered F := by simpa using (mem_inter.mp hxout).2
    apply hxnot
    simp only [covered, mem_biUnion]
    exact ⟨H, (hhit H hH).1, (mem_inter.mp hxAH).2⟩
  have hinter_disjoint (H K : Finset V) (hH : H ∈ hits F A) (hK : K ∈ hits F A)
      (hne : H ≠ K) : Disjoint (A ∩ H) (A ∩ K) := by
    rw [disjoint_left]
    intro x hxH hxK
    exact (disjoint_left.mp
      (h.disjointH H (hhit H hH).1 K (hhit K hK).1 hne))
        (mem_inter.mp hxH).2 (mem_inter.mp hxK).2
  have hseparated : Separated (cliquePieces F A) := by
    intro P hP Q hQ hPQ
    simp only [cliquePieces, mem_insert, mem_image] at hP hQ
    rcases hP with rfl | ⟨H, hH, rfl⟩
    · rcases hQ with rfl | ⟨K, hK, rfl⟩
      · exact (hPQ rfl).elim
      · exact houter_disjoint K hK
    · rcases hQ with rfl | ⟨K, hK, rfl⟩
      · exact (houter_disjoint H hH).symm
      · apply hinter_disjoint H K hH hK
        intro hHK
        subst K
        exact hPQ rfl
  have hnonempty : ∀ P ∈ cliquePieces F A, P.Nonempty := by
    intro P hP
    simp only [cliquePieces, mem_insert, mem_image] at hP
    rcases hP with rfl | ⟨H, hH, rfl⟩
    · exact houter
    · exact (hhit H hH).2
  have hcovered : covered (cliquePieces F A) = A := by
    ext x
    simp only [covered, mem_biUnion]
    constructor
    · rintro ⟨P, hP, hxP⟩
      simp only [cliquePieces, mem_insert, mem_image] at hP
      rcases hP with rfl | ⟨H, hH, rfl⟩
      · simp only [id_eq, mem_inter, mem_compl] at hxP
        exact hxP.1
      · simp only [id_eq, mem_inter] at hxP
        exact hxP.1
    · intro hxA
      by_cases hxF : x ∈ covered F
      · simp only [covered, mem_biUnion] at hxF
        obtain ⟨H, hHF, hxH⟩ := hxF
        refine ⟨A ∩ H, ?_, mem_inter.mpr ⟨hxA, hxH⟩⟩
        simp only [cliquePieces, mem_insert, mem_image]
        right
        refine ⟨H, ?_, rfl⟩
        simp only [hits, mem_filter]
        exact ⟨hHF, ⟨x, mem_inter.mpr ⟨hxA, hxH⟩⟩⟩
      · refine ⟨A ∩ (covered F)ᶜ, ?_, mem_inter.mpr ⟨hxA, ?_⟩⟩
        · simp [cliquePieces]
        · simpa
  have hinj : Set.InjOn (fun H : Finset V => A ∩ H) ↑(hits F A) := by
    intro H hH K hK hEq
    by_cases hne : H = K
    · exact hne
    exfalso
    obtain ⟨x, hxH⟩ := (hhit H hH).2
    change A ∩ H = A ∩ K at hEq
    have hxK : x ∈ A ∩ K := by rw [← hEq]; exact hxH
    exact (disjoint_left.mp (hinter_disjoint H K hH hK hne)) hxH hxK
  have houter_not_mem : A ∩ (covered F)ᶜ ∉ (hits F A).image (fun H => A ∩ H) := by
    intro hmem
    obtain ⟨H, hH, hEq⟩ := mem_image.mp hmem
    obtain ⟨x, hxout⟩ := houter
    have hxH : x ∈ A ∩ H := by rw [hEq]; exact hxout
    have hxnot : x ∉ covered F := by simpa using (mem_inter.mp hxout).2
    apply hxnot
    simp only [covered, mem_biUnion]
    exact ⟨H, (hhit H hH).1, (mem_inter.mp hxH).2⟩
  refine ⟨hseparated, hnonempty, hcovered, ?_⟩
  unfold cliquePieces
  rw [card_insert_of_not_mem houter_not_mem, card_image_iff.mpr hinj]

#print axioms CliqueTree.pieces_spec

end FractionalCuts
