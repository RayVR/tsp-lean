import ParallelLoads
import RegularGraphPoint
import IntegralLoads
import MatchingDecomposition

/-!
# Equal weights on individual edges of a multigraph

A common denominator gives a finite list of perfect matchings on vertex pairs.
The available copies of each pair give the individual edge labels.
-/

namespace OddMatching

open Finset FractionalCuts RailBridge RailBridge.Subdivision TourCertificate

noncomputable section

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] (g : E → W × W)
    {k : ℕ} (hk : 0 < k)

private def cap (p : W × W) : ℕ := ∑ e, edgeUse p.1 p.2 (g e).1 (g e).2

include hk

private theorem uniform_pairs (h : Point (graphPoint k g)) :
    ∃ q : ℕ, 0 < q ∧ ∃ d : Fin (k*q) → W → W → ℕ,
      (∀ j u w, d j u w = d j w u) ∧ (∀ j u, ∑ w, d j u w = 1) ∧
      ∀ u w, (∑ j, d j u w) ≤ ∑ e, q * edgeUse u w (g e).1 (g e).2 := by
  obtain ⟨J,_,p,A,hp,hn,hA,he⟩ := h.mixture
  let L (j : J) (r : W × W) : ℕ := if A j r.1 r.2 = 2 then 1 else 0
  have hc (j : J) (u w : W) : (L j (u,w) : ℝ) = A j u w / 2 := by
    rcases (hA j).entries u w with h0 | h2
    · norm_num [L,h0]
    norm_num [L,h2]
  have hcap (r : W × W) : (cap g r : ℝ) / k = graphPoint k g r.1 r.2 / 2 := by
    have hi (e) : (edgeUse r.1 r.2 (g e).1 (g e).2 : ℝ) =
        edgeInd (g e).1 (g e).2 r.1 r.2 := by
      simp [edgeUse,edgeInd,eq_comm,and_comm]
    unfold cap graphPoint
    rw [Nat.cast_sum]
    simp_rw [hi]
    ring
  have hfreq (r : W × W) : (∑ j, p j * (L j r : ℝ)) = (cap g r : ℝ) / k := by
    rcases r with ⟨u,w⟩
    simp only [hc,← mul_div_assoc,← sum_div,he,hcap]
  have ha (w : W × W → ℝ) (_ : ∀ r, 0 ≤ w r) :
      ∃ j, (∑ r, (L j r : ℝ) * w r) ≤ ∑ r, (cap g r : ℝ) / k * w r := by
    have hj : (univ : Finset J).Nonempty := by
      by_contra hj
      rw [not_nonempty_iff_eq_empty.mp hj,sum_empty] at hn
      norm_num at hn
    let c (j) := ∑ r, (L j r : ℝ) * w r
    obtain ⟨j,_,hm⟩ := exists_min_image univ c hj
    refine ⟨j,?_⟩
    calc
      c j = ∑ i, p i * c j := by rw [← sum_mul,hn,one_mul]
      _ ≤ ∑ i, p i * c i := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (hp i)
      _ = _ := by
        simp only [c,mul_sum,← mul_assoc]
        rw [sum_comm]
        simp_rw [← sum_mul,hfreq]
  obtain ⟨q,hq,f,hf⟩ := uniform_load k hk L (cap g) ha
  refine ⟨q,hq,fun j u w => L (f j) (u,w),?_,?_,?_⟩
  · intro j u w
    simp only [L,(hA (f j)).symm u w]
  · intro j u
    apply Nat.cast_injective (R := ℝ)
    simp only [Nat.cast_sum,hc,← sum_div,(hA (f j)).row]
    norm_num
  intro u w
  rw [← mul_sum]
  exact hf (u,w)

theorem Point.label_cover [DecidableEq E] (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hr : ∀ F : W → ℕ, (∑ e, (F (g e).1 + F (g e).2)) = k * ∑ u, F u)
    (h : Point (graphPoint k g)) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (F : J → Finset E),
      (∀ j u, ∃! e, e ∈ F j ∧ ((g e).1 = u ∨ (g e).2 = u)) ∧
      ∀ e, k * (univ.filter fun j => e ∈ F j).card = Fintype.card J := by
  obtain ⟨q,hq,d,hs,hd,hb⟩ := uniform_pairs g hk h
  obtain ⟨A,hA,ha⟩ := assign_pairs g hg (fun _ => q) d hs hb
  let T (u : W) := univ.filter fun e => (g e).1 = u ∨ (g e).2 = u
  have ht (e : E) : e ∈ T (g e).1 := by simp [T]
  have hn (u : W) : (T u).card = k := by
    have hdg := hr (fun z => if z = u then 1 else 0)
    simp only [sum_ite_eq',mem_univ,↓reduceIte,mul_one] at hdg
    rw [← hdg]
    unfold T
    rw [card_filter]
    refine sum_congr rfl fun e _ => ?_
    have := hg e
    split_ifs <;> simp_all
  have hdg (j u) : (∑ e ∈ T u, A j e) = 1 := by
    rw [← hd j u]
    simp_rw [ha]
    rw [sum_comm]
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    rw [← mul_sum]
    have he : (∑ w, edgeUse u w (g e).1 (g e).2) =
        (if (g e).1 = u then 1 else 0) + (if (g e).2 = u then 1 else 0) := by
      simp [edgeUse,sum_add_distrib,ite_and, sum_ite_irrel]
    rw [he]
    have := hg e
    split_ifs <;> simp_all
  have heq (e) : (∑ j, A j e) = q := by
    have hh (u : W) : (∑ e ∈ T u, ∑ j, A j e) = ∑ _e ∈ T u, q := by
      rw [sum_comm]
      simp [hdg,hn]
    exact (sum_eq_sum_iff_of_le (fun e _ => hA e)).mp (hh _) e (ht e)
  let F j := univ.filter fun e => 0 < A j e
  have hu (j e) : (if e ∈ F j then 1 else 0) = A j e := by
    have hl := (single_le_sum (f := A j) (fun _ _ => Nat.zero_le _) (ht e)).trans (hdg j _).le
    simp only [F,mem_filter,mem_univ,true_and]
    split <;> omega
  haveI : Nonempty (Fin (k*q)) := Fin.pos_iff_nonempty.mp (Nat.mul_pos hk hq)
  refine ⟨Fin (k*q),inferInstance,inferInstance,F,?_,?_⟩
  · intro j u
    have hc : ((T u).filter fun e => e ∈ F j).card = 1 := by
      rw [card_filter]
      simp_rw [hu,hdg]
    obtain ⟨e,hf⟩ := card_eq_one.mp hc
    have hi (l) : l ∈ F j ∧ ((g l).1 = u ∨ (g l).2 = u) ↔ l = e := by
      simpa [T,and_comm] using (Finset.ext_iff.mp hf l)
    exact ⟨e,(hi e).mpr rfl,fun l hl => (hi l).mp hl⟩
  intro e
  rw [card_filter,Fintype.card_fin]
  simp_rw [hu,heq]

#print axioms Point.label_cover

end
end OddMatching
