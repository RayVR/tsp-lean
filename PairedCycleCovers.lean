import EightClasses
import CubicTours
import Mathlib.InformationTheory.Hamming

/-!
# Two cycle double covers and a perfect matching double cover

Give the eight classes in each cover three-bit names.
For each edge, add the two Hamming distances between its labels.
A lower bound of four on these sums is equivalent to a perfect matching double cover.
-/

namespace RailBridge.CycleClasses

open Finset Subdivision

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

/-- Each edge has two names in each cover. Their two distances must total four or more. -/
def PairedCovers (R : Equiv.Perm (I × Bool)) : Prop :=
  ∃ a b : Bool → I → Word, (∀ t, DoubleCover R (a t) (b t)) ∧
    ∀ i, 4 ≤ ∑ t, hammingDist (a t i) (b t i)

private theorem zeros (e : Fin (3*2) ≃ Bool × Fin 3) (x : Bool → Word) :
    (univ.filter fun j => x (e j).1 (e j).2 = 0).card +
      (∑ t, hammingNorm (x t)) = 6 := by
  rw [card_filter,Equiv.sum_comp e (fun a => if x a.1 a.2 = 0 then 1 else 0),
    Fintype.sum_prod_type,← sum_add_distrib]
  have h (t : Bool) : (∑ k, if x t k = 0 then 1 else 0) + hammingNorm (x t) = 3 := by
    rw [← card_filter,hammingNorm,filter_card_add_filter_neg_card_eq_card]
    simp
  simp_rw [h]
  exact (show (∑ _ : Bool, (3 : ℕ)) = 6 by simp)

private theorem size_of_sum (a b : Word) : hammingDist a b = hammingNorm (a + b) := by
  rw [hammingDist_eq_hammingNorm]
  congr 1
  funext i
  exact CharTwo.sub_eq_add (a i) (b i)

/-- Recover the six perfect matchings from the coordinates on which the names agree. -/
theorem PairedCovers.cover (h : PairedCovers R) : Cover R 2 := by
  obtain ⟨a,b,hd,hc⟩ := h
  let e : Fin (3*2) ≃ Bool × Fin 3 := Fintype.equivOfCardEq (by simp)
  let x (i : I) (t : Bool) := a t i + b t i
  let D (j : Fin (3*2)) := univ.filter fun i => x i (e j).1 (e j).2 = 0
  apply cover_of_hits D
  · intro i
    have hi := hc i
    simp only [size_of_sum] at hi
    change 4 ≤ ∑ t, hammingNorm (x i t) at hi
    simp only [D,mem_filter,mem_univ,true_and]
    have := zeros e (x i)
    omega
  intro j p
  let t := (e j).1
  let k := (e j).2
  have hz (u v w : ZMod 2) : u + v + w = 0 →
      1 ≤ (if u = 0 then 1 else 0) + (if v = 0 then 1 else 0) +
        (if w = 0 then 1 else 0) := by revert u v w; decide
  simp only [Hits,D,mem_filter,mem_univ,true_and]
  exact hz _ _ _ (congrFun ((hd t).flow p) k)

/-- Any division of the six matchings into two ordered triples gives the covers. -/
theorem paired_of_cover (hR : ∀ p, R (R (R p)) = p)
    (e : Fin (3*2) ≃ Bool × Fin 3) (h : Cover R 2) : PairedCovers R := by
  obtain ⟨D,hm,hc⟩ := h
  let x (t : Bool) (i : I) : Word := fun k => if i ∈ D (e.symm (t,k)) then 0 else 1
  have hw (i) : (∑ t, hammingNorm (x t i)) = 4 := by
    have hi := zeros e (fun t => x t i)
    have hm' (j) : x (e j).1 i (e j).2 = 0 ↔ i ∈ D j := by
      simp [x]
    simp only [hm',hc] at hi
    omega
  have hn (t i) : x t i ≠ 0 := by
    intro h
    have b : ∀ s, hammingNorm (x s i) ≤ 3 :=
      fun s => (hammingNorm_le_card_fintype (x := x s i)).trans (by simp)
    have he := hw i
    rw [Fintype.sum_bool] at he
    cases t
    · have := b true
      rw [h,hammingNorm_zero,add_zero] at he
      omega
    have := b false
    rw [h,hammingNorm_zero,zero_add] at he
    omega
  have hs (t p) : around R (fun q => x t q.1) p = 0 := by
    funext k
    have hh := hm (e.symm (t,k)) p
    simp only [Hits] at hh
    simp only [around,Pi.add_apply,Pi.zero_apply,x]
    split_ifs at hh ⊢ <;> first | omega | decide
  choose a b hd hf using fun t => realize hR (hn t) (hs t)
  exact ⟨a,b,hd,fun i => by simp only [size_of_sum,hf,hw,le_refl]⟩

theorem paired_iff_cover (hR : ∀ p, R (R (R p)) = p) :
    PairedCovers R ↔ Cover R 2 :=
  ⟨PairedCovers.cover,paired_of_cover hR (Fintype.equivOfCardEq (by simp))⟩

/-- The exact test on a simple cubic graph. No assumption about bridges is necessary. -/
theorem cubic_iff_paired {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hg : G.IsRegularOfDegree 3) :
    ∃ (d : (↥G.edgeSet × Bool) ≃ G.Dart) (R : Equiv.Perm (↥G.edgeSet × Bool)),
      (∀ p, (d p).edge = p.1.val) ∧ (∀ p, d (p.1, !p.2) = (d p).symm) ∧
      (∀ p, R (R (R p)) = p) ∧ (∀ p q, Same R p q ↔ (d p).fst = (d q).fst) ∧
      (PerfectCover G 2 ↔ PairedCovers R) := by
  obtain ⟨d,R,he,ht,hl,hr,_,hs⟩ := exists_cubic_darts hg
  have hc : Cover R 2 ↔ PerfectCover G 2 := cubic_matching hg d R he ht hl hr hs 2
  exact ⟨d,R,he,ht,hr,hs,hc.symm.trans (paired_iff_cover hr).symm⟩

#print axioms PairedCovers.cover
#print axioms paired_of_cover
#print axioms paired_iff_cover
#print axioms cubic_iff_paired

end RailBridge.CycleClasses
