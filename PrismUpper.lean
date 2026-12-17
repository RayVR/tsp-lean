import OddConditioning
import CombGap

namespace PrismUpper
open Finset FractionalCuts

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

abbrev P (I : Type*) := I × Bool

omit [Nontrivial I] in
/-- One vertical edge and no diagonal edges leave one unit in the top row. -/
theorem horizontal_sum (m : Finset (P I × P I) → ℝ) (T : Finset (P I × P I)) (u : I)
    (hv : m (insert ((u,true),(u,false)) T) = m T)
    (hz : ∀ v : I, v ≠ u → m (insert ((u,true),(v,false)) T) = 0)
    (hall : ∑ v, m (insert ((u,true),v) T) = 2 * m T) :
    ∑ v, m (insert ((u,true),(v,true)) T) = m T := by
  have hbottom : ∑ v : I, m (insert ((u,true),(v,false)) T) = m T := by
    rw [← add_sum_erase univ (fun v => m (insert ((u,true),(v,false)) T)) (mem_univ u),hv]
    exact (add_eq_left.mpr (sum_eq_zero fun v hvu => hz v (mem_erase.mp hvu).1))
  rw [Fintype.sum_prod_type_right,Fintype.sum_bool,hbottom] at hall
  linarith

/-- The fractional comb value is not possible with positive odd conditioning. -/
theorem conditioned_strict
    (d : ℕ) (hcard : Fintype.card I = 2*d+1)
    (m : Finset ((I × Bool) × (I × Bool)) → ℝ)
    (hm : m ∅ = 1)
    (hbox : ∀ S, S.card ≤ d → ∀ u v,
      0 ≤ m (insert (u,v) S) ∧ m (insert (u,v) S) ≤ m S)
    (hsymm : ∀ S, S.card ≤ d → ∀ u v,
      m (insert (u,v) S) = m (insert (v,u) S))
    (hdiag : ∀ S, S.card ≤ d → ∀ u, m (insert (u,u) S) = 0)
    (hsum : ∀ S, S.card ≤ d → ∀ u,
      ∑ v, m (insert (u,v) S) = 2 * m S)
    (hfeas : SubtourFeasible (fun u v => m {(u,v)})) :
    4 * (Fintype.card I : ℝ) <
      objective (CombGap.cost (I := I)) (fun u v => m {(u,v)}) := by
  have hdpos : 0 < d := by
    have hi : 1 < Fintype.card I := Fintype.one_lt_card
    rw [hcard] at hi
    omega
  have hempty : (∅ : Finset (P I × P I)).card ≤ d := by
    simp only [card_empty]
    exact Nat.le_of_lt hdpos
  let x : P I → P I → ℝ := fun u v => m {(u,v)}
  have hx : SubtourFeasible x := hfeas
  have hxrow (u : P I) : ∑ v, x u v = 2 := by
    simpa [x,hm] using hsum ∅ hempty u
  have hxone (u : P I) : x u (u.1,!u.2) ≤ 1 := by
    simpa [x,hm] using (hbox ∅ hempty u (u.1,!u.2)).2
  have hcost (u v : P I) :
      CombGap.cost u v * x u v =
        3 * x u v - 2 * (if v = (u.1,!u.2) then x u v else 0) +
          (if u.1 ≠ v.1 ∧ u.2 ≠ v.2 then x u v else 0) := by
    by_cases huv : u = v
    · subst v
      rw [hx.diag_zero]
      simp
    rcases u with ⟨i,b⟩
    rcases v with ⟨j,c⟩
    cases b
    · cases c
      · by_cases hij : i = j
        · exact (huv (Prod.ext hij rfl)).elim
        · simp [CombGap.cost,hij]
      · by_cases hij : i = j
        · subst j
          simp [CombGap.cost]
          ring
        · simp [CombGap.cost,hij,Ne.symm hij]
          ring
    · cases c
      · by_cases hij : i = j
        · subst j
          simp [CombGap.cost]
          ring
        · simp [CombGap.cost,hij,Ne.symm hij]
          ring
      · by_cases hij : i = j
        · exact (huv (Prod.ext hij rfl)).elim
        · simp [CombGap.cost,hij]
  have hrow (u : P I) :
      ∑ v, CombGap.cost u v * x u v =
        6 - 2 * x u (u.1,!u.2) +
          ∑ v, if u.1 ≠ v.1 ∧ u.2 ≠ v.2 then x u v else 0 := by
    calc
      _ = ∑ v, (3 * x u v -
          2 * (if v = (u.1,!u.2) then x u v else 0) +
          (if u.1 ≠ v.1 ∧ u.2 ≠ v.2 then x u v else 0)) :=
        sum_congr rfl fun v _ => hcost u v
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hxrow]
        simp
        ring
  have hrow_lower (u : P I) : 4 ≤ ∑ v, CombGap.cost u v * x u v := by
    rw [hrow]
    have ho := hxone u
    have hn : 0 ≤ ∑ v, if u.1 ≠ v.1 ∧ u.2 ≠ v.2 then x u v else 0 :=
      sum_nonneg fun v _ => by split <;> simp [hx.nonneg]
    linarith
  change 4 * (Fintype.card I : ℝ) < objective CombGap.cost x
  apply lt_of_not_ge
  intro hle
  have htotal : ∑ u, ∑ v, CombGap.cost u v * x u v =
      8 * (Fintype.card I : ℝ) := by
    have hlo : 8 * (Fintype.card I : ℝ) ≤
        ∑ u, ∑ v, CombGap.cost u v * x u v := by
      calc
        _ = ∑ _u : P I, (4 : ℝ) := by
          simp [Fintype.card_prod]
          ring
        _ ≤ _ := sum_le_sum fun u _ => hrow_lower u
    unfold objective at hle
    linarith
  have hrow_eq (u : P I) : ∑ v, CombGap.cost u v * x u v = 4 := by
    have hz : ∑ u : P I, ((∑ v, CombGap.cost u v * x u v) - 4) = 0 := by
      rw [sum_sub_distrib,htotal]
      simp [Fintype.card_prod]
      ring
    have hzero := (sum_eq_zero_iff_of_nonneg
      (fun q _ => sub_nonneg.mpr (hrow_lower q))).mp hz u (mem_univ u)
    linarith
  have hvertical (u : P I) : x u (u.1,!u.2) = 1 := by
    have he := hrow_eq u
    rw [hrow] at he
    have ho := hxone u
    have hn : 0 ≤ ∑ v, if u.1 ≠ v.1 ∧ u.2 ≠ v.2 then x u v else 0 :=
      sum_nonneg fun v _ => by split <;> simp [hx.nonneg]
    linarith
  have hoblique (u v : P I) (hc : u.1 ≠ v.1) (hr : u.2 ≠ v.2) : x u v = 0 := by
    have he := hrow_eq u
    rw [hrow,hvertical] at he
    have hz : (∑ q, (if u.1 ≠ q.1 ∧ u.2 ≠ q.2 then x u q else (0 : ℝ))) = 0 := by
      linarith
    have hv := (sum_eq_zero_iff_of_nonneg
      (fun q _ => by
        by_cases hq : u.1 ≠ q.1 ∧ u.2 ≠ q.2
        · simp [hq,hx.nonneg]
        · simp [hq])).mp hz v (mem_univ v)
    simpa [hc,hr] using hv
  have zero_propagates (e : P I × P I) (he : x e.1 e.2 = 0) :
      ∀ S, S.card ≤ d → m (insert e S) = 0 := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simpa [x] using he
    | @insert f T hf ih =>
      have hT : T.card ≤ d := (card_le_card (subset_insert f T)).trans hS
      have heT : (insert e T).card ≤ d := by
        calc
          _ ≤ T.card + 1 := card_insert_le _ _
          _ = (insert f T).card := (card_insert_of_not_mem hf).symm
          _ ≤ d := hS
      have hu := (hbox (insert e T) heT f.1 f.2).2
      rw [insert_comm f e,ih hT] at hu
      have hn := (hbox (insert f T) hS e.1 e.2).1
      linarith
  have one_propagates (e : P I × P I) (he : x e.1 e.2 = 1) :
      ∀ S, S.card ≤ d → m (insert e S) = m S := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simpa [x,hm] using he
    | @insert f T hf ih =>
      have hT : T.card ≤ d := (card_le_card (subset_insert f T)).trans hS
      have heT : (insert e T).card ≤ d := by
        calc
          _ ≤ T.card + 1 := card_insert_le _ _
          _ = (insert f T).card := (card_insert_of_not_mem hf).symm
          _ ≤ d := hS
      have hsmall (z : P I) : (insert (f.1,z) T).card ≤ d := by
        calc
          _ ≤ T.card + 1 := card_insert_le _ _
          _ = (insert f T).card := (card_insert_of_not_mem hf).symm
          _ ≤ d := hS
      have hle (z : P I) :
          m (insert (f.1,z) (insert e T)) ≤ m (insert (f.1,z) T) := by
        have hu := (hbox (insert (f.1,z) T) (hsmall z) e.1 e.2).2
        rwa [insert_comm e (f.1,z)] at hu
      have hz : ∑ z : P I,
          (m (insert (f.1,z) T) - m (insert (f.1,z) (insert e T))) = 0 := by
        rw [sum_sub_distrib,hsum T hT,hsum (insert e T) heT,ih hT]
        ring
      have hterm := (sum_eq_zero_iff_of_nonneg
        (fun z _ => sub_nonneg.mpr (hle z))).mp hz f.2 (mem_univ f.2)
      have heq : m (insert (f.1,f.2) (insert e T)) = m (insert (f.1,f.2) T) := by
        linarith
      simpa [insert_comm e f] using heq
  let lift : I × I → (P I × P I) := fun e => ((e.1,true),(e.2,true))
  let top : Finset (I × I) → ℝ := fun S => m (S.image lift)
  have htop_empty : top ∅ = 1 := by simp [top,hm]
  have htop_nonneg : ∀ S : Finset (I × I), S.card ≤ d → ∀ u v,
      0 ≤ top (insert (u,v) S) := by
    intro S hS u v
    have hi : (S.image lift).card ≤ d := (card_image_le.trans hS)
    simpa [top,lift] using (hbox (S.image lift) hi (u,true) (v,true)).1
  have htop_symm : ∀ S : Finset (I × I), S.card ≤ d → ∀ u v,
      top (insert (u,v) S) = top (insert (v,u) S) := by
    intro S hS u v
    have hi : (S.image lift).card ≤ d := card_image_le.trans hS
    simpa [top,lift] using hsymm (S.image lift) hi (u,true) (v,true)
  have htop_diag : ∀ S : Finset (I × I), S.card ≤ d → ∀ u,
      top (insert (u,u) S) = 0 := by
    intro S hS u
    have hi : (S.image lift).card ≤ d := card_image_le.trans hS
    simpa [top,lift] using hdiag (S.image lift) hi (u,true)
  have htop_sum : ∀ S : Finset (I × I), S.card ≤ d → ∀ u,
      ∑ v, top (insert (u,v) S) = top S := by
    intro S hS u
    let T := S.image lift
    have hT : T.card ≤ d := card_image_le.trans hS
    have hv : m (insert ((u,true),(u,false)) T) = m T :=
      one_propagates _ (hvertical (u,true)) T hT
    have hz (v : I) (hne : v ≠ u) : m (insert ((u,true),(v,false)) T) = 0 :=
      zero_propagates _ (hoblique (u,true) (v,false) (Ne.symm hne) (by simp)) T hT
    simpa [top,lift,T] using horizontal_sum m T u hv hz (hsum T hT (u,true))
  exact OddConditioning.odd_perfect_matching_infeasible hcard top htop_empty
    htop_nonneg htop_symm htop_diag htop_sum

#print axioms conditioned_strict
end PrismUpper
