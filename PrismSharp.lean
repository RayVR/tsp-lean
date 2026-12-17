import TriangleComb
import PrismPrice

/-!
The three-column comb gives the odd-prism price without column equalities.
-/

namespace PrismSharp

open Finset LiteralLifting LiftedSubtour PrismSigned PrismDefect PrismPrice

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem triangle_base
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u,v) S) N))
    (S : Finset (P I × P I)) (R : Finset I)
    (hbudget : S.card + 1 ≤ L) (hR : R.card = 3)
    (hrow : ∀ u, ∑ v, horiz m b S u v = m S + vertGap m b S u - diag m b S u) :
    m S ≤ ∑ i ∈ R, OddDefect.loss (vertGap m b) (diag m b) (horiz m b) S R i := by
  obtain ⟨a,c,e,hac,hae,hce,rfl⟩ := Finset.card_eq_three.mp hR
  let A : P I := (a,b)
  let C : P I := (c,b)
  let E : P I := (e,b)
  let A' : P I := (a,!b)
  let C' : P I := (c,!b)
  let E' : P I := (e,!b)
  let f : P I × P I := (A,C)
  have hposCard : (insert f S).card ≤ L := (Finset.card_insert_le f S).trans hbudget
  have hp := (hfeas (insert f S) [] (by simpa using hposCard)).comb_of_fixed
    (show A ≠ C by simp [A,C,hac])
    (show A ≠ E by simp [A,E,hae])
    (show C ≠ E by simp [C,E,hce])
    (show A' ∉ ({A,C,E} : Finset (P I)) by simp [A,A',C,E])
    (show C' ∉ ({A,C,E} : Finset (P I)) by simp [A,C,C',E])
    (show E' ∉ ({A,C,E} : Finset (P I)) by simp [A,C,E,E'])
    (Or.inr (by simp [f]))
  have hn := (hfeas S [f] (by simpa using hbudget)).comb_of_fixed
    (show A ≠ C by simp [A,C,hac])
    (show A ≠ E by simp [A,E,hae])
    (show C ≠ E by simp [C,E,hce])
    (show A' ∉ ({A,C,E} : Finset (P I)) by simp [A,A',C,E])
    (show C' ∉ ({A,C,E} : Finset (P I)) by simp [A,C,C',E])
    (show E' ∉ ({A,C,E} : Finset (P I)) by simp [A,C,E,E'])
    (Or.inl (by simp [eval,f]))
  simp only [eval,List.foldr,List.foldl,Finset.insert_idem] at hn
  simp only [Finset.insert_comm f] at hn
  have hcomb :
      horiz m b S a c + horiz m b S a e + horiz m b S c e +
        m (insert (vertArc b a) S) + m (insert (vertArc b c) S) +
          m (insert (vertArc b e) S) ≤ 4*m S := by
    simp only [eval,List.foldr,List.foldl] at hp
    dsimp only [A,C,E,A',C',E',f] at hp hn
    simp only [horiz,horizArc,vertArc] at hp hn ⊢
    linarith
  have hScard : S.card ≤ L := by omega
  have hF : feasible (m S) (fun u v => m (insert (u,v) S)) := by
    simpa only [eval] using hfeas S [] (by simpa using hScard)
  have hrowa := hrow a
  have hrowc := hrow c
  have hrowe := hrow e
  let out : Finset I := ({a,c,e} : Finset I)ᶜ
  have hparta := Finset.sum_add_sum_compl ({a,c,e} : Finset I) (horiz m b S a)
  have hpartc := Finset.sum_add_sum_compl ({a,c,e} : Finset I) (horiz m b S c)
  have hparte := Finset.sum_add_sum_compl ({a,c,e} : Finset I) (horiz m b S e)
  change (∑ i ∈ ({a,c,e} : Finset I), horiz m b S a i) +
    ∑ i ∈ out, horiz m b S a i = ∑ i, horiz m b S a i at hparta
  change (∑ i ∈ ({a,c,e} : Finset I), horiz m b S c i) +
    ∑ i ∈ out, horiz m b S c i = ∑ i, horiz m b S c i at hpartc
  change (∑ i ∈ ({a,c,e} : Finset I), horiz m b S e i) +
    ∑ i ∈ out, horiz m b S e i = ∑ i, horiz m b S e i at hparte
  rw [← hparta] at hrowa
  rw [← hpartc] at hrowc
  rw [← hparte] at hrowe
  have haa : horiz m b S a a = 0 := hF.diag (a,b)
  have hcc : horiz m b S c c = 0 := hF.diag (c,b)
  have hee : horiz m b S e e = 0 := hF.diag (e,b)
  have hca : horiz m b S c a = horiz m b S a c := hF.symm (c,b) (a,b)
  have hea : horiz m b S e a = horiz m b S a e := hF.symm (e,b) (a,b)
  have hec : horiz m b S e c = horiz m b S c e := hF.symm (e,b) (c,b)
  simp [hac,hae,hce,haa,hcc,hee,hca,hea,hec] at hrowa hrowc hrowe
  rw [Finset.sum_insert (by simp [hac,hae]),Finset.sum_insert (by simp [hce]),
    Finset.sum_singleton]
  unfold OddDefect.loss
  dsimp only [out] at hrowa hrowc hrowe
  have hva : m (insert (vertArc b a) S) = m S - vertGap m b S a := by
    rw [vertGap,sub_sub_cancel]
  have hvc : m (insert (vertArc b c) S) = m S - vertGap m b S c := by
    rw [vertGap,sub_sub_cancel]
  have hve : m (insert (vertArc b e) S) = m S - vertGap m b S e := by
    rw [vertGap,sub_sub_cancel]
  rw [hva,hvc,hve] at hcomb
  linarith

/-- The odd-prism deficiency bound needs only `2*d-1` signed literals. -/
theorem defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hd : 1 ≤ d) (hcard : Fintype.card I = 2*d+1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2*d-1 →
      feasible (eval m S N) (fun u v => eval m (insert (u,v) S) N)) :
    (1 : ℝ) ≤ ∑ i : I,
      (1 - m {((i,b),(i,!b))} +
        ∑ j ∈ Finset.univ.erase i, m {((i,b),(j,!b))}) := by
  have h := PrismDefect.hypotheses m (d-1) b (fun S N hSN => hfeas S N (by omega))
  have hok : PrismDefect.ok (d-1) (∅ : Finset (P I × P I)) (d-1) := by
    simp [PrismDefect.ok]
  have hcard' : (Finset.univ : Finset I).card = 2*(d-1)+3 := by
    simp only [Finset.card_univ,hcard]
    omega
  have hmain := OddDefect.mass_le_sum_loss_from h 3 (fun S R hS hR =>
    triangle_base m (2*d-1) b hfeas S R (by unfold PrismDefect.ok at hS; omega)
      hR (h.row_sum S 0 hS)) (d-1) Finset.univ ∅ hok hcard'
  simpa [hm0,PrismDefect.vertGap,PrismDefect.diag,PrismDefect.vertArc,
    PrismDefect.diagArc,OddDefect.loss] using hmain

/-- Level `2*d-1` gives the full odd-prism price without column equalities. -/
theorem objective_ge
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hd : 1 ≤ d) (hcard : Fintype.card I = 2*d+1)
    (h : Signed (2*d-1) m) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) +
          3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u,v)} := by
  have hx : feasible 1 (baseProj m) := h.base
  have hdef : (1 : ℝ) ≤ vertGapSum (baseProj m) + diagSum (baseProj m) := by
    have hdg := defect_ge_one m d true hd hcard h.normalized h.tests
    simpa [vertGapSum,diagSum,baseProj,Finset.sum_add_distrib] using hdg
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have hextra : (1 : ℝ) ≤
      2 * vertGapSum (baseProj m) + diagSum (baseProj m) := by linarith
  have hcost := cost_eq 1 3 (baseProj m) hx
  have h4 : (1 : ℝ) + 3 = 4 := by norm_num
  have hcoef : (3 : ℝ) - 1 = 2 := by norm_num
  have hcongr :
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) +
          (if u.1 = v.1 then 0 else (3 : ℝ))) * baseProj m u v =
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) +
          3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u,v)} := by
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : u.1 = v.1 <;> simp [h1,baseProj]
  rw [h4,hcoef,hcongr] at hcost
  rw [hcost]
  linarith

/-- For `p=2*d+1`, level `p-2` proves the integer prism price. -/
theorem odd_level_upper [Nontrivial I]
    (ho : Odd (Fintype.card I)) (hn : 3 ≤ Fintype.card I)
    (m : Finset (P I × P I) → ℝ) (h : Signed (Fintype.card I - 2) m) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) +
          3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u,v)} := by
  obtain ⟨d,hdcard⟩ := ho
  have hd : 1 ≤ d := by omega
  have hlevel : Fintype.card I - 2 = 2*d-1 := by omega
  rw [hlevel] at h
  exact objective_ge m d hd hdcard h

#print axioms defect_ge_one
#print axioms objective_ge
#print axioms odd_level_upper
end PrismSharp
