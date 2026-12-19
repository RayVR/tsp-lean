import SquareSeparation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Interior square edges

A tight cut contains an even number of fractional square edges on each shore.
Thus a square that follows one cut axis has a second square partner.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ}

private def interior (c : Bool × Bool → Bool) (b : Bool) : ℕ :=
  (univ.filter fun p => c p = b ∧ c (next p) = b).card

private def halfInside (h : Point v x) (S : Finset V) : SimpleGraph V where
  Adj a b := a ∈ S ∧ b ∈ S ∧ x a b = 1 / 2
  symm a b hab := ⟨hab.2.1,hab.1,by rw [← h.feasible.symm]; exact hab.2.2⟩
  loopless a hab := by
    have := hab.2.2
    rw [h.feasible.diag_zero] at this
    norm_num at this

private def unitInside (h : Point v x) (S : Finset V) : SimpleGraph V where
  Adj a b := a ∈ S ∧ b ∈ S ∧ x a b = 1
  symm a b hab := ⟨hab.2.1,hab.1,by rw [← h.feasible.symm]; exact hab.2.2⟩
  loopless a hab := by
    have := hab.2.2
    rw [h.feasible.diag_zero] at this
    norm_num at this

omit [Fintype I] [DecidableEq I] in
private theorem Point.card_four_le (h : Point v x) (i : I) : 4 ≤ Fintype.card V := by
  let e : Bool × Bool → V := fun p => v (i,p)
  have he : Function.Injective e := by
    intro p q hpq
    exact (Prod.mk_inj.mp (h.injective hpq)).2
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective e he

omit [Fintype I] [DecidableEq I] in
private theorem Point.entry_cases (h : Point v x) (i : I) (a b : V) :
    x a b = 0 ∨ x a b = 1 / 2 ∨ x a b = 1 := by
  by_cases hz : x a b = 0
  · exact Or.inl hz
  have hab : a ≠ b := by
    intro hab
    subst b
    exact hz (h.feasible.diag_zero a)
  have hc := h.card_four_le i
  have hle : x a b ≤ 1 :=
    HalfCuts.subtour_edge_le_one (by omega : 3 ≤ Fintype.card V) h.feasible hab
  by_cases ho : x a b = 1
  · exact Or.inr (Or.inr ho)
  have hp : 0 < x a b := lt_of_le_of_ne (h.feasible.nonneg a b) (Ne.symm hz)
  have hl : x a b < 1 := lt_of_le_of_ne hle ho
  obtain ⟨j,p,hp⟩ := h.support a b hp hl
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr (Or.inl (h.half j p))
  · exact Or.inr (Or.inl (by rw [h.feasible.symm]; exact h.half j p))

omit [DecidableEq I] in
private theorem Point.half_count (h : Point v x) (S : Finset V) :
    (univ.filter fun e : V × V => e.1 ∈ S ∧ e.2 ∈ S ∧ x e.1 e.2 = 1 / 2).card =
      2 * ∑ i, (univ.filter fun p => v (i,p) ∈ S ∧ v (i,next p) ∈ S).card := by
  classical
  let g := fun e : I × ((Bool × Bool) × Bool) =>
    (v (e.1,(squareOrdered e.2).1),v (e.1,(squareOrdered e.2).2))
  have hg : Function.Injective g := h.ordered_injective
  let D := univ.filter fun e : I × ((Bool × Bool) × Bool) =>
    (g e).1 ∈ S ∧ (g e).2 ∈ S
  let T := univ.filter fun e : V × V => e.1 ∈ S ∧ e.2 ∈ S ∧ x e.1 e.2 = 1 / 2
  have himage : D.image g = T := by
    ext e
    change e ∈ D.image g ↔ e ∈ T
    constructor
    · simp only [mem_image,D,T,mem_filter,mem_univ,true_and]
      rintro ⟨a,ha,rfl⟩
      refine ⟨ha.1,ha.2,?_⟩
      rcases a with ⟨i,p,b⟩
      cases b
      · exact h.half i p
      · rw [h.feasible.symm]
        exact h.half i p
    · simp only [mem_filter,mem_univ,true_and,mem_image,D,T]
      rintro ⟨he1,he2,he⟩
      have hp : 0 < x e.1 e.2 := by rw [he]; norm_num
      have hl : x e.1 e.2 < 1 := by rw [he]; norm_num
      obtain ⟨i,p,hp⟩ := h.support _ _ hp hl
      rcases hp with ⟨hp1,hp2⟩ | ⟨hp1,hp2⟩
      · refine ⟨(i,(p,false)),?_,?_⟩
        · exact ⟨by simpa [g,squareOrdered] using (hp1 ▸ he1),
            by simpa [g,squareOrdered] using (hp2 ▸ he2)⟩
        · exact Prod.ext hp1.symm hp2.symm
      · refine ⟨(i,(p,true)),?_,?_⟩
        · exact ⟨by simpa [g,squareOrdered] using (hp1 ▸ he1),
            by simpa [g,squareOrdered] using (hp2 ▸ he2)⟩
        · exact Prod.ext hp1.symm hp2.symm
  have hT : T.card = D.card := by rw [← himage,card_image_of_injective _ hg]
  have hD : D.card = 2 *
      (∑ i, (univ.filter fun p => v (i,p) ∈ S ∧ v (i,next p) ∈ S).card) := by
    rw [card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
    simp only [D,g,squareOrdered,ite_false,ite_true]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,card_eq_sum_ones,sum_filter]
    simp [g,squareOrdered]
    have hs (p : Bool × Bool) :
        (if v (i,next p) ∈ S ∧ v (i,p) ∈ S then 1 else 0) =
          if v (i,p) ∈ S ∧ v (i,next p) ∈ S then 1 else 0 := by
      by_cases h1 : v (i,p) ∈ S <;> by_cases h2 : v (i,next p) ∈ S <;> simp [h1,h2]
    simp_rw [hs]
    ring
  change T.card = _
  omega

omit [DecidableEq I] in
private theorem inside_sum (h : Point v x) (i : I) (S : Finset V) :
    ∃ b : ℕ, crossWeight x S S =
      (∑ j, (univ.filter fun p => v (j,p) ∈ S ∧ v (j,next p) ∈ S).card) + 2 * b := by
  let H := halfInside h S
  let U := unitInside h S
  letI : DecidableRel H.Adj := Classical.decRel _
  letI : DecidableRel U.Adj := Classical.decRel _
  let a := H.edgeFinset.card
  let b := U.edgeFinset.card
  refine ⟨b,?_⟩
  have hh := H.two_mul_card_edgeFinset
  have hu := U.two_mul_card_edgeFinset
  have hc := h.half_count S
  have ha : a = ∑ j, (univ.filter fun p => v (j,p) ∈ S ∧ v (j,next p) ∈ S).card := by
    have hh0 : 2 * a =
        (univ.filter fun e : V × V => e.1 ∈ S ∧ e.2 ∈ S ∧ x e.1 e.2 = 1 / 2).card := by
      have hs : (univ.filter fun p : V × V => H.Adj p.1 p.2) =
          univ.filter fun e : V × V => e.1 ∈ S ∧ e.2 ∈ S ∧ x e.1 e.2 = 1 / 2 := by
        ext p
        simp [H,halfInside]
      rw [← hs]
      exact hh
    omega
  rw [← ha]
  have hh' : (2 : ℝ) * a =
      (((S ×ˢ S).filter fun p => x p.1 p.2 = 1 / 2).card : ℝ) := by
    have hs : (univ.filter fun p : V × V => H.Adj p.1 p.2) =
        (S ×ˢ S).filter fun p => x p.1 p.2 = 1 / 2 := by
      ext p
      simp [H,halfInside]
      tauto
    rw [← hs]
    exact_mod_cast hh
  have hu' : (2 : ℝ) * b =
      (((S ×ˢ S).filter fun p => x p.1 p.2 = 1).card : ℝ) := by
    have hs : (univ.filter fun p : V × V => U.Adj p.1 p.2) =
        (S ×ˢ S).filter fun p => x p.1 p.2 = 1 := by
      ext p
      simp [U,unitInside]
      tauto
    rw [← hs]
    exact_mod_cast hu
  have hs (q : ℝ) :
      (∑ u ∈ S, ∑ w ∈ S, if x u w = q then (1 : ℝ) else 0) =
        (((S ×ˢ S).filter fun p => x p.1 p.2 = q).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [sum_filter]
    exact (sum_product' S S fun u w => if x u w = q then (1 : ℝ) else 0).symm
  have he (u w : V) :
      x u w = (1 / 2 : ℝ) * (if x u w = 1 / 2 then 1 else 0) +
        (if x u w = 1 then 1 else 0) := by
    rcases h.entry_cases i u w with h0 | hh | h1
    · simp [h0]
    · simp [hh]
    · simp [h1]
  rw [crossWeight]
  calc
    (∑ u ∈ S, ∑ w ∈ S, x u w) =
        ∑ u ∈ S, ∑ w ∈ S,
          ((1 / 2 : ℝ) * (if x u w = 1 / 2 then 1 else 0) +
            (if x u w = 1 then 1 else 0)) := by
          apply sum_congr rfl
          intro u hu
          apply sum_congr rfl
          intro w hw
          exact he u w
    _ = (1 / 2 : ℝ) *
          (∑ u ∈ S, ∑ w ∈ S, if x u w = 1 / 2 then 1 else 0) +
        (∑ u ∈ S, ∑ w ∈ S, if x u w = 1 then 1 else 0) := by
          simp_rw [sum_add_distrib, ← mul_sum]
    _ = _ := by
      rw [hs, hs, ← hh', ← hu']
      ring

private theorem along_interior {c : Bool × Bool → Bool} {d : Bool}
    (h : Along c d) : interior c true = 1 ∧ interior c false = 1 := by
  obtain ⟨t,ht⟩ := h
  cases d <;> cases t <;> simp [interior, ht, axis, next]
  all_goals decide

private theorem along_of_mod_interior (c : Bool × Bool → Bool) (b : Bool)
    (h : interior c b % 2 = 1) : ∃ d, Along c d := by
  have ht : ∀ a e f g s : Bool,
      let u := fun p : Bool × Bool => if p.1 then if p.2 then a else e else if p.2 then f else g
      interior u s % 2 = 1 → ∃ d t, ∀ p, u p = (axis d p ^^ t) := by decide
  have he : c = fun p : Bool × Bool =>
      if p.1 then if p.2 then c (true,true) else c (true,false)
      else if p.2 then c (false,true) else c (false,false) := by
    funext p
    rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  rw [he] at h ⊢
  exact ht _ _ _ _ b h

omit [DecidableEq I] in
theorem Point.partner_of_along (h : Point v x) {f : V → Bool} (hf : price x f = 2)
    {i : I} {d : Bool} (hi : Along (view v f i) d) :
    ∃ j e, i ≠ j ∧ Along (view v f j) e := by
  classical
  let S := univ.filter fun a => f a = true
  have hdelta : fee f = CutObjectives.delta S := by
    funext a b
    simp [fee,CutObjectives.delta,S]
  have hcut : cutWeight x S = 2 := by
    change objective (fee f) x = 2 at hf
    rw [hdelta,CutObjectives.objective_delta h.feasible.symm] at hf
    exact hf
  obtain ⟨b,hinside⟩ := inside_sum h i S
  let n := ∑ j, interior (view v f j) true
  have hcount : n = ∑ j,
      (univ.filter fun p => v (j,p) ∈ S ∧ v (j,next p) ∈ S).card := by
    apply sum_congr rfl
    intro j hj
    simp [n,interior,view,S]
  rw [← hcount] at hinside
  have htotal := cutWeight_eq_two_mul_card_sub h.feasible.row_sum S
  rw [hcut,hinside] at htotal
  have hreal : (2 : ℝ) * S.card = 2 + n + 2 * b := by
    linarith
  have hnat : 2 * S.card = 2 + n + 2 * b := by exact_mod_cast hreal
  have hneven : Even n := by
    rw [Nat.even_iff]
    omega
  let Q := univ.filter fun j => Odd (interior (view v f j) true)
  have hQeven : Even Q.card := by
    apply (even_sum_iff_even_card_odd (s := univ) fun j =>
      interior (view v f j) true).mp
    simpa [n] using hneven
  have hii := (along_interior hi).1
  have hiQ : i ∈ Q := by
    simp only [Q,mem_filter,mem_univ,true_and]
    rw [hii]
    exact odd_one
  have hQtwo : 2 ≤ Q.card := by
    obtain ⟨k,hk⟩ := hQeven
    have hp : 0 < Q.card := card_pos.mpr ⟨i,hiQ⟩
    omega
  have hj : ∃ j ∈ Q, j ≠ i := by
    by_contra hno
    have hsub : Q ⊆ {i} := by
      intro j hj
      have hji : j = i := by
        by_contra hne
        exact hno ⟨j,hj,hne⟩
      simp [hji]
    have := card_le_card hsub
    simp at this
    omega
  obtain ⟨j,hjQ,hji⟩ := hj
  have hjodd : Odd (interior (view v f j) true) := by simpa [Q] using hjQ
  have hjmod : interior (view v f j) true % 2 = 1 := by
    obtain ⟨k,hk⟩ := hjodd
    omega
  obtain ⟨e,he⟩ := along_of_mod_interior _ _ hjmod
  exact ⟨j,e,hji.symm,he⟩

#print axioms Point.partner_of_along

omit [DecidableEq I] in
theorem Point.integer_price (h : Point v x) (i : I) (f : V → Bool) :
    ∃ n : ℕ, price x f = (n : ℝ) := by
  let S := univ.filter fun a => f a = true
  let k := ∑ j, (univ.filter fun p => v (j,p) ∈ S ∧ v (j,next p) ∈ S).card
  obtain ⟨b,hb⟩ := inside_sum h i S
  have hc : crossWeight x S S = ((k + 2 * b : ℕ) : ℝ) := by
    simpa [k] using hb
  have hprice : price x f = ((2 * S.card : ℕ) : ℝ) - ((k + 2 * b : ℕ) : ℝ) := by
    have he : fee f = CutObjectives.delta S := by
      funext a b
      simp [fee,CutObjectives.delta,S]
    change objective (fee f) x = _
    rw [he,CutObjectives.objective_delta h.feasible.symm,
      cutWeight_eq_two_mul_card_sub h.feasible.row_sum S,hc]
    norm_num
  have hp : 0 ≤ price x f := by
    unfold price objective
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun a _ =>
      mul_nonneg (fee_nonneg f _ a) (h.feasible.nonneg _ a))
  rw [hprice,sub_nonneg] at hp
  have hl : k + 2 * b ≤ 2 * S.card := by exact_mod_cast hp
  exact ⟨2 * S.card - (k + 2 * b),by rw [Nat.cast_sub hl,hprice]⟩

end
end SquareAxes
