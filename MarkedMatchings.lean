import CubicCuts
import MarkedAtoms
import MarkedSplitCover

/-!
# Six edges on proper cuts of a cubic line graph

A nonconstant majority on the triangles gives three or more minority ends.
For a constant majority, each edge of the other color has two minority ends.
-/
namespace RailBridge.Paired
open Finset Subdivision

variable {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm (V × Bool)}

theorem six_of_triangles
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : V × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card) :
    SixCuts (fun a => (a.1,(R a).1)) := by
  intro S hS hT
  let z := fun i => decide (i ∈ S)
  have he : boundary (fun a => (a.1,(R a).1)) z =
      (univ.filter fun a => z a.1 ≠ z (R a).1).card := by
    simp only [boundary,card_filter,jump,ite_not]
  rw [he,minority_count R z htri,card_filter,Fintype.sum_prod_type]
  let f := majority R z
  let L := fun i : V => ∑ b : Bool, if z i ≠ f (i,b) then 1 else 0
  change 6 ≤ 2 * ∑ i, L i
  by_cases hn : PathSubtour.Nonconstant f
  · have hc := h3 f (fun p => (majority_rotate R z htri p).symm) hn
    rw [card_filter] at hc
    have hle : 3 ≤ ∑ i, L i := by
      refine hc.trans (sum_le_sum fun i _ => ?_)
      dsimp only [L]
      rw [Fintype.sum_bool]
      exact (show ∀ a b c : Bool, (if a ≠ b then 1 else 0) ≤
        (if c ≠ b then 1 else 0) + (if c ≠ a then 1 else 0) by decide)
        (f (i,false)) (f (i,true)) (z i)
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < S.card by omega)
  have hc : ∀ a, f a = f (u,false) := fun a => not_ne_iff.mp fun h => hn ⟨_,_,h⟩
  cases h : f (u,false)
  · have heq (i) : L i = if i ∈ S then 2 else 0 := by
      by_cases hi : i ∈ S <;> simp [L,Fintype.sum_bool,hc,h,z,hi]
    simp_rw [heq]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
    omega
  · have heq (i) : L i = if i ∈ Sᶜ then 2 else 0 := by
      by_cases hi : i ∈ S <;> simp [L,Fintype.sum_bool,hc,h,z,hi]
    simp_rw [heq]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
    omega

/-- A uniform list on the line graph with the triangle marks gives a matching cover.
No condition on components enters this implication. -/
theorem cover_of_colors (hR : ∀ a, a.1 ≠ (R a).1) (htri : ∀ p, R (R (R p)) = p)
    {k : ℕ} (x : Fin (3*k) → V × Bool → Bool)
    (he : ∀ i, Parity (fun a => (a.1,(R a).1)) (x i))
    (hm : ∀ v, 2*k ≤ (univ.filter fun i => x i (v,false) ≠ x i (R.symm (v,false))).card) :
    Cover R k := by
  refine LineCore.cover_of_parities hR htri (fun i e => (x i e).toNat) ?_ ?_
  · intro i v
    simpa only [Parity,rotation_star hR] using he i v
  intro v
  refine (hm v).trans (card_le_card fun i hi => ?_)
  rw [mem_filter,LineCore.side_sum_symm hR]
  exact ⟨mem_univ _,(show ∀ a b : Bool, a ≠ b → Odd (a.toNat+b.toNat) by decide)
    _ _ (mem_filter.mp hi).2⟩

#print axioms six_of_triangles
#print axioms cover_of_colors

end RailBridge.Paired

/-!
# The matching law forced by triangle marks

A lower bound on separation at each marked pair gives equality at each pair.
Each sample of positive weight gives one perfect matching.
-/
namespace RailBridge.Paired
open Finset Subdivision Subdivision.LineCore
noncomputable section

variable {V Ω : Type} [DecidableEq V] [Fintype V] [Fintype Ω]
    {R : Equiv.Perm (V × Bool)} {p : Ω → ℝ} {X : Ω → V × Bool → Bool}

def equalMarks (R : Equiv.Perm (V × Bool)) (x : V × Bool → Bool) : Finset V :=
  univ.filter fun v => x (v,false) = x (R.symm (v,false))

theorem hit_of_colors (hR : ∀ a, a.1 ≠ (R a).1) (htri : ∀ p, R (R (R p)) = p)
    {x : V × Bool → Bool} (he : Parity (fun a => (a.1,(R a).1)) x) (a : V × Bool) :
    1 ≤ Hits R (equalMarks R x) a := by
  have ht (b : V × Bool) : b.1 ∈ equalMarks R x ↔ x b = x (R (R b)) := by
    have hi (c) : Even (∑ e ∈ side R c, (x e).toNat) ↔ x c = x (R (R c)) := by
      rw [side_sum hR htri]
      exact (show ∀ u v : Bool, Even (u.toNat + v.toNat) ↔ u = v by decide) _ _
    obtain ⟨i,b⟩ := b
    have hz : R.symm (i,false) = R (R (i,false)) :=
      R.injective ((R.apply_symm_apply _).trans (htri _).symm)
    simp only [equalMarks,mem_filter,mem_univ,true_and,hz]
    cases b
    · rfl
    rw [← hi,← hi]
    have h := he i
    obtain ⟨_,_,hd,hu,_⟩ := Subdivision.LineCore.split hR i
    rw [rotation_star hR,← hu,sum_union hd,Nat.even_iff] at h
    rw [Nat.even_iff,Nat.even_iff]
    omega
  simp only [Hits,ht,htri]
  exact (show ∀ u v w : Bool, 1 ≤ (if u = w then 1 else 0) +
    (if v = u then 1 else 0) + (if w = v then 1 else 0) by decide) _ _ _

/-- The equal pairs select each vertex with probability one third. -/
theorem matching_of_colors
    (hR : ∀ a, a.1 ≠ (R a).1) (htri : ∀ a, R (R (R a)) = a)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : ∀ i, Parity (fun a => (a.1,(R a).1)) (X i))
    (hm : ∀ v, 2/3 ≤ sep p X (v,false) (R.symm (v,false))) :
    (∀ i, 0 < p i → Matching R (equalMarks R (X i))) ∧
    ∀ v, (∑ i, if v ∈ equalMarks R (X i) then p i else 0) = 1/3 := by
  let d := fun i => equalMarks R (X i)
  let m (v : V) := ∑ i, if v ∈ d i then p i else 0
  have hbound (v) : m v ≤ 1/3 := by
    have h : m v + sep p X (v,false) (R.symm (v,false)) = 1 := by
      refine Eq.trans ?_ hs
      rw [sep,rate,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [d,equalMarks,mem_filter,mem_univ,true_and,diff]
      split <;> ring
    linarith [hm v]
  have heq (a : V × Bool) :
      (∑ i, p i * (Hits R (d i) a : ℝ)) = m a.1 + m (R a).1 + m (R (R a)).1 := by
    simp only [m,Hits,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib]
  have hmin (a) (i) : 1 ≤ (Hits R (d i) a : ℝ) := by
    exact_mod_cast hit_of_colors hR htri (he i) a
  have hsum (a) : 1 ≤ (∑ i, p i * (Hits R (d i) a : ℝ)) := by
    refine hs.symm.le.trans (sum_le_sum fun i _ => ?_)
    exact le_mul_of_one_le_right (hp i) (hmin a i)
  constructor
  · intro j hj a
    by_contra hn
    have hj' := hit_of_colors hR htri (he j) a
    have hj'' : 1 < (Hits R (d j) a : ℝ) := by
      exact_mod_cast lt_of_le_of_ne hj' (Ne.symm hn)
    have hlt : (∑ i, p i) < ∑ i, p i * (Hits R (d i) a : ℝ) :=
      sum_lt_sum (fun i _ => le_mul_of_one_le_right (hp i) (hmin a i))
        ⟨j,mem_univ _,lt_mul_of_one_lt_right hj hj''⟩
    rw [heq,hs] at hlt
    linarith [hbound a.1,hbound (R a).1,hbound (R (R a)).1]
  · intro v
    let a := (v,false)
    have ha := hsum a
    rw [heq] at ha
    change m a.1 = _
    linarith [hbound a.1,hbound (R a).1,hbound (R (R a)).1]

#print axioms matching_of_colors

end
end RailBridge.Paired
