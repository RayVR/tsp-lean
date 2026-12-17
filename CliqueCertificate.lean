import CliquePieces
import HandleDistance
import LineCuts
import OrientedMix

/-!
# One certificate for clique trees and path inequalities

Each tooth has one piece for each incident handle and one outer piece.
The sum of the handle cut distances satisfies the same lower bounds
as the line distance for paths.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

namespace CliqueTree
variable {V : Type} [Fintype V] [DecidableEq V] {F G : Finset (Finset V)}
variable (h : CliqueTree F G)
include h

private theorem distance_ge (A : Finset V) (ha : A ∈ G) (a b : V)
    (hap : apart (cliquePieces F A) a b) : 1 ≤ handleDistance F a b := by
  obtain ⟨ha',hb',hn⟩ := hap
  rw [(h.pieces_spec A ha).2.2.1] at ha' hb'
  by_contra! hs
  have same (H : Finset V) (hh : H ∈ F) : a ∈ H ↔ b ∈ H := by
    have hlt : delta H a b < 1 :=
      lt_of_le_of_lt (single_le_sum (fun K _ => delta_nonneg K a b) hh) hs
    by_cases hu : a ∈ H <;> by_cases hv : b ∈ H <;> simp_all [delta]
  apply hn
  by_cases hw : a ∈ covered F
  · obtain ⟨H,hh,haH⟩ := mem_biUnion.mp hw
    have hhit : H ∈ hits F A := mem_filter.mpr ⟨hh,a,mem_inter.mpr ⟨ha',haH⟩⟩
    exact ⟨A ∩ H,mem_insert_of_mem (mem_image.mpr ⟨H,hhit,rfl⟩),
      mem_inter.mpr ⟨ha',haH⟩,mem_inter.mpr ⟨hb',(same H hh).mp haH⟩⟩
  have hb0 : b ∉ covered F := by
    intro hb
    obtain ⟨H,hh,hbH⟩ := mem_biUnion.mp hb
    exact hw (mem_biUnion.mpr ⟨H,hh,(same H hh).mpr hbH⟩)
  exact ⟨_,mem_insert_self _ _,mem_inter.mpr ⟨ha',mem_compl.mpr hw⟩,
    mem_inter.mpr ⟨hb',mem_compl.mpr hb0⟩⟩

theorem certificate :
    ∃ (J : Type) (_ : Fintype J) (S : J → Finset V) (w : J → ℝ) (R : V → V → ℝ),
      OrientedBound S w R (fun a b => handleDistance F a b + handleDistance G a b) ∧
      (∑ j, w j) = 3 * (G.card : ℝ) + F.card - 1 := by
  let B := fun i : ↥G => cliquePieces F i.val
  have hsize := h.teeth_lower
  have hpos := card_pos.mpr h.handles
  haveI : Nontrivial ↥G :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have spec (i : ↥G) := h.pieces_spec _ i.property
  have hc (i : ↥G) : covered (B i) = i.val := (spec i).2.2.1
  have hd (i j : ↥G) (hne : i ≠ j) : Disjoint (covered (B i)) (covered (B j)) := by
    rw [hc,hc]
    exact h.disjointT _ i.property _ j.property (fun he => hne (Subtype.ext he))
  have hn (i : ↥G) : 2 ≤ (B i).card := by
    rw [show (B i).card = _ from (spec i).2.2.2]
    exact Nat.succ_le_succ (card_pos.mpr (h.meeting _ i.property))
  obtain ⟨S,w,ho,hw⟩ := distance_certificate (B := B) (d := handleDistance F)
    (w := fun _ => 1) (fun i => (spec i).1) hn (fun i => (spec i).2.1) hd
    (handleDistance_symm F) (handleDistance_triangle F)
    (fun i v a b h1 h2 h3 => by simpa using handleDistance_four F v a b h1 h2 h3)
    (fun _ => zero_le_one) (fun i => h.distance_ge _ i.property)
  have hg : (fun a b => handleDistance F a b + ∑ i : ↥G, 1 * delta (covered (B i)) a b) =
      (fun a b => handleDistance F a b + handleDistance G a b) := by
    funext a b
    simp only [hc,one_mul,handleDistance]
    rw [sum_coe_sort G (fun A => delta A a b)]
  rw [hg] at ho
  refine ⟨_,inferInstance,S,w,_,ho,?_⟩
  have he : (∑ A ∈ G, ((hits F A).card : ℝ)) + 1 = (F.card : ℝ) + G.card := by
    exact_mod_cast (show (∑ A ∈ G, (hits F A).card) + 1 = F.card + G.card by
      rw [incidence_count F G,h.size])
  have hn' (i : ↥G) : (B i).card = (hits F i.val).card + 1 := (spec i).2.2.2
  rw [hw]
  simp only [hn',Nat.cast_add,Nat.cast_one,mul_one,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_coe,sum_coe_sort G (fun A => ((hits F A).card : ℝ))]
  linarith

end CliqueTree

#print axioms CliqueTree.certificate
end
end FractionalCuts
