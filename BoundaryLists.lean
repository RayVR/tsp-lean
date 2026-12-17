import TreeBalance
import EndpointNames
import Mathlib.Combinatorics.Colex

namespace TourDecomposition
open Finset TreeBalance SelectedCutTours TSPRealTours

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A cell has at most two exterior sides in the initial tree.
Select the first side in colex order. The remaining vertices give the second side. -/
def boundaryList (F : Finset (Finset V)) (B : Finset V → Finset V) (C : Finset V) : Finset V :=
  let options := (F.filter fun P => P ⊆ Cᶜ ∧ Cᶜ \ P ∈ F).image Colex.toColex
  if h : options.Nonempty then
    let P := (options.min' h).ofColex
    B P ∪ B (Cᶜ \ P)
  else ∅

theorem boundaryList_spec (F : Finset (Finset V)) (B : Finset V → Finset V) (C : Finset V)
    (hv : IsTwoBoundary F C) :
    ∃ P ∈ F, ∃ Q ∈ F, C = (P ∪ Q)ᶜ ∧ boundaryList F B C = B P ∪ B Q := by
  obtain ⟨P,Q,hp,hq,hd,he⟩ := hv
  let options := (F.filter fun P => P ⊆ Cᶜ ∧ Cᶜ \ P ∈ F).image Colex.toColex
  have hv' : Cᶜ = P ∪ Q := by rw [he,compl_compl]
  have h : options.Nonempty := by
    apply image_nonempty.mpr
    refine ⟨P,mem_filter.mpr ⟨hp,?_⟩⟩
    rw [hv',union_sdiff_cancel_left hd]
    exact ⟨subset_union_left,hq⟩
  have hm := min'_mem options h
  obtain ⟨U,hu,heq⟩ := mem_image.mp hm
  obtain ⟨hu,hs,hv⟩ := mem_filter.mp hu
  refine ⟨U,hu,Cᶜ \ U,hv,by rw [union_comm,sdiff_union_of_subset hs,compl_compl],?_⟩
  simp only [boundaryList]
  rw [dif_pos h,← heq]

theorem boundaryList_size (F : Finset (Finset V)) (B : Finset V → Finset V)
    {k : ℕ} (hk : ∀ P ∈ F, (B P).card ≤ k) (C : Finset V) :
    (boundaryList F B C).card ≤ 2*k := by
  simp only [boundaryList]
  split
  · rename_i h
    obtain ⟨P,hP,he⟩ := mem_image.mp (min'_mem _ h)
    obtain ⟨hp,_,hq⟩ := mem_filter.mp hP
    rw [← he]
    exact (card_union_le _ _).trans ((Nat.add_le_add (hk _ hp) (hk _ hq)).trans (two_mul k).ge)
  · simp

/-- Lookup of the dirty vertices by prefix length and binary prefix. -/
def cellList (F : Finset (Finset V)) (B : Finset V → Finset V) (a : V → ℕ) (H d j : ℕ) :=
  boundaryList F B (univ.filter fun x => block a H d x = j)

/-- Each clean entry leaves one of the two exterior sides. -/
theorem cellList_clean (F : Finset (Finset V)) (B : Finset V → Finset V) (a : V → ℕ) (H : ℕ)
    (hp : ∀ d ≤ H, ∀ z : V,
      IsTwoBoundary F (univ.filter fun x => block a H d x = block a H d z))
    (r : V) (l : List V) (hc : ∀ P ∈ F, ∀ t : Bool,
      ((entries (fun v => if v ∈ P then t else !t) r l).filter
        (fun e => e.1 ∉ B P ∧ e.2 ∉ B P)).card ≤ 1) :
    ∀ z t d, d ≤ H → (clean a H (cellList F B a H) z t r l d).card ≤ 2 := by
  intro z t d hd
  obtain ⟨P,hP,Q,hQ,he,hD⟩ := boundaryList_spec F B _ (hp d hd z)
  have hmem (v : V) : block a H d v = block a H d z ↔ v ∉ P ∧ v ∉ Q := by
    have hv := congrArg (fun X : Finset V => v ∈ X) he
    simpa using (Iff.of_eq hv)
  let G := fun R : Finset V =>
    (entries (fun v => if v ∈ R then !t else !(!t)) r l).filter
      (fun e => e.1 ∉ B R ∧ e.2 ∉ B R)
  have hcard : (G P ∪ G Q).card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (hc P hP (!t)) (hc Q hQ (!t)))
  refine le_trans (card_le_card ?_) hcard
  intro e he'
  unfold clean cellList at he'
  rw [hD] at he'
  cases t <;> simp [G,side,hmem] at he' ⊢ <;> tauto

#print axioms boundaryList_spec
#print axioms boundaryList_size
#print axioms cellList_clean
end TourDecomposition
