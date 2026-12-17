import ThetaCuts
import Mathlib.Data.Fintype.BigOperators

/-!
The graph has two copies of a set of cliques.
The fixed pairs at the three path ends connect the two copies.
Each city also receives one unit of matching weight in its clique.
-/

namespace ThetaFrame
open Finset

abbrev City (H I : Type) := (Bool × H) × I

variable {H I : Type} [DecidableEq H] [DecidableEq I]

/-- The path ends connect to their copies in the other part. -/
def link (σ : H × I → H × I) (u : City H I) : City H I :=
  let x := (u.1.2,u.2)
  let z := if σ x = x then !u.1.1 else u.1.1
  ((z,(σ x).1),(σ x).2)

/-- The sum of a fixed pair and fractional pair weights in each clique. -/
def network (σ : H × I → H × I) (X : Bool × H → I → I → ℝ)
    (u v : City H I) :=
  (if link σ u = v then (1:ℝ) else 0) + if u.1 = v.1 then X u.1 u.2 v.2 else 0

variable [Fintype I] [Fintype H] {B : ℕ} {σ : H × I → H × I}

theorem Wide.involutive (h : Wide B σ) : Function.Involutive (link σ) := by
  rintro ⟨⟨z,v⟩,i⟩
  by_cases he : σ (v,i) = (v,i)
  · simp [link,he]
  · simp [link,h.inv (v,i),he,Ne.symm he]

theorem Wide.separate (h : Wide B σ) (u : City H I) : (link σ u).1 ≠ u.1 := by
  rintro he
  rcases u with ⟨⟨z,v⟩,i⟩
  have hf : σ (v,i) = (v,i) := h.proper _ (congrArg Prod.snd he)
  cases z <;> simp [link,hf] at he

/-- Internal crossing weight with a term for each direction. -/
def localCut (X : I → I → ℝ) (f : I → Bool) :=
  ∑ i, ∑ j ∈ univ.filter (fun j => f i ≠ f j), X i j

omit [DecidableEq H] [Fintype H] [DecidableEq I] in
theorem local_nonneg {X : I → I → ℝ} (hn : ∀ i j, 0 ≤ X i j) (f : I → Bool) :
    0 ≤ localCut X f :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => hn i j

omit [DecidableEq H] [Fintype H] in
theorem local_single {X : I → I → ℝ}
    (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0) (hr : ∀ i, ∑ j, X i j = 1)
    (f : I → Bool) (b : Bool) (hc : (univ.filter fun i => f i ≠ b).card = 1) :
    localCut X f = 2 := by
  obtain ⟨a,ha⟩ := card_eq_one.mp hc
  have he (i) : f i ≠ b ↔ i = a := by
    rw [← mem_singleton, ← ha,mem_filter]
    simp
  have hu (i j) :
      (if f i ≠ f j then X i j else (0:ℝ)) =
        (if i = a then X i j else 0) + if j = a then X i j else 0 := by
    by_cases hi : i = a
    · subst i
      by_cases hj : j = a
      · subst j
        simp [hd]
      have he' : f j = b := not_not.mp (mt (he j).mp hj)
      simp [he',(he a).mpr rfl,hj]
    have he' : f i = b := not_not.mp (mt (he i).mp hi)
    by_cases hj : j = a
    · subst j
      simp [he',Ne.symm ((he a).mpr rfl),hi]
    have hq : f j = b := not_not.mp (mt (he j).mp hj)
    simp [he',hq,hi,hj]
  unfold localCut
  simp_rw [sum_filter,hu,sum_add_distrib]
  rw [sum_comm (f := fun i j => if i = a then X i j else 0)]
  simp only [sum_ite_eq',mem_univ,if_true,hr]
  simp_rw [show ∀ i, X i a = X a i from fun i => hs i a]
  rw [hr]
  norm_num

private theorem pair_total (σ : H × I → H × I) (f : City H I → Bool) :
    let g := fun z (x : H × I) => f ((z,x.1),x.2)
    (∑ u : City H I, if f u ≠ f (link σ u) then (1:ℝ) else 0) =
      ((changes σ (g false)).card : ℝ) + (changes σ (g true)).card +
        2 * (railChanges σ (g false) (g true)).card := by
  intro g
  have hsum (F : City H I → ℝ) :
      ∑ u, F u = ∑ x : H × I, (F ((false,x.1),x.2) + F ((true,x.1),x.2)) := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
    exact add_comm _ _
  rw [hsum]
  simp only [changes,railChanges,tips,univ_product_univ,filter_filter,card_filter,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : σ x = x
  · simp [link,g,hx,ne_comm (a := f ((true,x.1),x.2)),two_mul]
    split_ifs <;> norm_num
  · simp [link,g,hx]

/-- Sum the internal clique weights and all fixed crossings. -/
theorem network_cut (σ : H × I → H × I) (X : Bool × H → I → I → ℝ)
    (f : City H I → Bool) :
    let g := fun z (x : H × I) => f ((z,x.1),x.2)
    let y := fun z v => localCut (X (z,v)) (fun i => f ((z,v),i))
    (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), network σ X u v) =
      (((changes σ (g false)).card : ℝ) + ∑ v, y false v) +
      (((changes σ (g true)).card : ℝ) + ∑ v, y true v) +
      2 * (railChanges σ (g false) (g true)).card := by
  intro g y
  have hrow (u : City H I) :
      (∑ v ∈ univ.filter (fun v => f u ≠ f v), network σ X u v) =
        (if f u ≠ f (link σ u) then (1:ℝ) else 0) +
          (∑ j ∈ univ.filter (fun j => f u ≠ f (u.1,j)), X u.1 u.2 j) := by
    unfold network
    rw [sum_add_distrib]
    congr 1
    · simp
    · rw [sum_filter, Fintype.sum_prod_type]
      rw [sum_eq_single u.1]
      · simp [sum_filter]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
  simp_rw [hrow]
  rw [sum_add_distrib,pair_total]
  have hw :
      (∑ u : City H I, (∑ j ∈ univ.filter (fun j => f u ≠ f (u.1,j)), X u.1 u.2 j)) =
        ∑ z, ∑ v, y z v := by
    simp only [y,localCut,Fintype.sum_prod_type]
  rw [hw,Fintype.sum_bool]
  dsimp [g]
  ring

/-- The two side estimates give the full subtour inequality for a network of cliques. -/
theorem Wide.network_lower (h : Wide B σ) (X : Bool × H → I → I → ℝ)
    (hn : ∀ w i j, 0 ≤ X w i j) (hs : ∀ w i j, X w i j = X w j i)
    (hd : ∀ w i, X w i i = 0) (hr : ∀ w i, ∑ j, X w i j = 1)
    (ha : ∀ (z : Bool) (g : H × I → Bool), (changes σ g).card < 4 →
        (∑ v, localCut (X (z,v)) (fun i => g (v,i))) < 4 →
        ∃ b, ((univ.filter fun x => g x ≠ b).image Prod.fst).card ≤ B)
    (f : City H I → Bool) (hne : ∃ u v, f u ≠ f v) :
    2 ≤ (1 / 2 : ℝ) * ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), network σ X u v := by
  let g := fun z (x : H × I) => f ((z,x.1),x.2)
  let y := fun z v => localCut (X (z,v)) (fun i => f ((z,v),i))
  rw [network_cut]
  have hneq : ∃ z w x x', g z x ≠ g w x' := by
    obtain ⟨⟨⟨z,v⟩,i⟩,⟨⟨w,u⟩,j⟩,hne'⟩ := hne
    exact ⟨z,w,(v,i),(u,j),hne'⟩
  have ht := h.two g y (fun z v => local_nonneg (hn (z,v)) _)
    (fun z v b hb => (local_single (hs (z,v)) (hd _) (hr _) _ b hb).ge)
    (fun z => ha z (g z)) hneq
  linarith

#print axioms Wide.network_lower

end ThetaFrame
