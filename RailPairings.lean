import RailTriples
import PairingTours

/-!
# Two choices at the first three cities of a path

A marked path uses the edges at distance two. Each other path uses the consecutive edges.
Each selected cap edge starts at the tip or its neighbor. A switch exchanges
these two starts and changes the edge into the third city.
-/

namespace RailBridge.Subdivision.Triangles

open Finset CircuitSwitch

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {R : Equiv.Perm (I × Bool)} {D : Finset I} {S : Finset (I × Bool)}

/-- Mark the paths in `D`. Use the direct cap edges in `S`.
Each tip has one direct edge or one edge from a marked neighbor.
Each marked tip also sends an edge from its own neighbor on the path. -/
structure Selection (R : Equiv.Perm (I × Bool)) (D : Finset I) (S : Finset (I × Bool)) : Prop where
  count : ∀ p, (if p ∈ S then 1 else 0) + (if R p ∈ S then 1 else 0) +
    (if p.1 ∈ D then 1 else 0) = 1
  connected : ∀ g : I → Bool, (∀ p, p ∈ S ∨ p.1 ∈ D → g p.1 = g (R p).1) → ∀ i j, g i = g j

/-- Indices where the lower end sends a cap edge. -/
def active (D : Finset I) (S : Finset (I × Bool)) : Finset I :=
  univ.filter fun i => i ∈ D ∨ (i,false) ∈ S

theorem mem_active {i : I} : i ∈ active D S ↔ i ∈ D ∨ (i,false) ∈ S := by
  simp [active]

omit [Fintype I] in
theorem Selection.exclusive (h : Selection R D S) {p : I × Bool} (hp : p ∈ S) : p.1 ∉ D := by
  have hc := h.count p
  intro hi
  simp only [if_pos hp,if_pos hi] at hc
  omega

/-- The city two steps from the lower tip. -/
def third (n : ℕ) (i : I) : City I (n+2) := (i,(0 : Fin (n+1)).succ.succ)

/-- The four cities in the exchange, in cyclic order. -/
def site (n : ℕ) (R : Equiv.Perm (I × Bool)) (i : I) : Fin 4 → City I (n+2) :=
  ![tip _ (R (i,false)),tip _ (i,false),third n i,inner n (i,false)]

/-- The edges with upper index three or more never change. -/
def tailEdge (D : Finset I) (i : I) (t : Fin n) : City I (n+2) × City I (n+2) :=
  ((i,if i ∈ D then t.succ.castSucc.castSucc else t.succ.succ.castSucc),(i,t.succ.succ.succ))

/-- Fixed edges consist of the tails, the first two steps that are outside the
switches, and the two types of cap edges at upper tips. -/
abbrev FixedEdges (n : ℕ) (D : Finset I) (S : Finset (I × Bool)) :=
  (I × Fin n) ⊕ ↥(univ.filter fun i => i ∉ D) ⊕ ↥(univ.filter fun i => i ∉ active D S) ⊕
    ↥(univ.filter fun i => (i,true) ∈ S) ⊕ ↥D

def fixedEdge (n : ℕ) (R : Equiv.Perm (I × Bool)) (D : Finset I) (S : Finset (I × Bool)) :
    FixedEdges n D S → City I (n+2) × City I (n+2)
  | .inl (i,t) => tailEdge D i t
  | .inr (.inl i) => (tip _ (i.val,false),inner n (i.val,false))
  | .inr (.inr (.inl i)) => (inner n (i.val,false),third n i.val)
  | .inr (.inr (.inr (.inl i))) => (tip _ (i.val,true),tip _ (R (i.val,true)))
  | .inr (.inr (.inr (.inr i))) => (inner n (i.val,true),tip _ (R (i.val,true)))

omit [Fintype I] [DecidableEq I] in
theorem site_injective (n : ℕ) (hR : ∀ p, p.1 ≠ (R p).1) (i : I) :
    Function.Injective (site n R i) := by
  intro a b
  have h : i ≠ (R (i,false)).1 := hR (i,false)
  have h02 : (0 : Fin (n+3)) ≠ 2 := fun h => absurd (congrArg Fin.val h) (by decide : 0 ≠ 2)
  have h12 : (1 : Fin (n+3)) ≠ 2 := fun h => absurd (congrArg Fin.val h) (by decide : 1 ≠ 2)
  fin_cases a <;> fin_cases b <;> simp [site,tip,inner,third,h,h.symm,h02,h02.symm,h12,h12.symm]

theorem fixed_ne (hR : ∀ p, p.1 ≠ (R p).1) (e : FixedEdges n D S) :
    (fixedEdge n R D S e).1 ≠ (fixedEdge n R D S e).2 := by
  rcases e with ⟨i,t⟩ | (i | (i | (i | i)))
  · by_cases h : i ∈ D <;> simp [fixedEdge,tailEdge,h,Fin.ext_iff]
  · simp [fixedEdge,tip,inner]
  · simp [fixedEdge,third,inner,Fin.ext_iff]
  · exact fun h => hR (i.val,true) (congrArg (fun z : City I (n+2) => z.1) h)
  · exact fun h => hR (i.val,true) (congrArg (fun z : City I (n+2) => z.1) h)

/-- The price change from the second pairing to the first pairing. -/
def change (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ) (i : I) : ℝ :=
  pairPrice (site n R i) true c - pairPrice (site n R i) false c

/-- The reference cost uses both strands on each marked path. -/
def initial (R : Equiv.Perm (I × Bool)) (D : Finset I) (S : Finset (I × Bool))
    (c : City I (n+2) → City I (n+2) → ℝ) : ℝ :=
  (∑ i, if i ∈ D then skips c i else steps c i) +
  ∑ p, ((if p ∈ S then c (tip _ p) (tip _ (R p)) else 0) +
    if p.1 ∈ D then c (inner n p) (tip _ (R p)) else 0)

private theorem fixed_cost (R : Equiv.Perm (I × Bool)) (D : Finset I) (S : Finset (I × Bool))
    (c : City I (n+2) → City I (n+2) → ℝ) :
    (∑ e, c (fixedEdge n R D S e).1 (fixedEdge n R D S e).2) =
      ∑ i, ((∑ t : Fin n, c (tailEdge D i t).1 (tailEdge D i t).2) +
        (if i ∉ D then c (tip _ (i,false)) (inner n (i,false)) else 0) +
        (if i ∉ active D S then c (inner n (i,false)) (third n i) else 0) +
        (if (i,true) ∈ S then c (tip _ (i,true)) (tip _ (R (i,true))) else 0) +
        if i ∈ D then c (inner n (i,true)) (tip _ (R (i,true))) else 0) := by
  simp only [FixedEdges,Fintype.sum_sum_type,Fintype.sum_prod_type,fixedEdge,sum_add_distrib]
  rw [sum_coe_sort (univ.filter fun i => i ∉ D)
      (fun i => c (tip _ (i,false)) (inner n (i,false))),
    sum_coe_sort (univ.filter fun i => i ∉ active D S)
      (fun i => c (inner n (i,false)) (third n i)),
    sum_coe_sort (univ.filter fun i => (i,true) ∈ S)
      (fun i => c (tip _ (i,true)) (tip _ (R (i,true)))),
    sum_coe_sort D (fun i => c (inner n (i,true)) (tip _ (R (i,true))))]
  simp only [sum_filter]
  rw [← sum_filter (p := fun i => i ∈ D),filter_mem_eq_inter,univ_inter]
  ring

private theorem reference_cost (h : Selection R D S)
    (c : City I (n+2) → City I (n+2) → ℝ) (hs : ∀ u v, c u v = c v u) :
    pairedCost (fun i : ↥(active D S) => site n R i.val) (fixedEdge n R D S)
      (fun i => decide (i.val ∉ D)) c = initial R D S c := by
  rw [pairedCost,fixed_cost,sum_coe_sort (active D S)
    (fun i => pairPrice (site n R i) (decide (i ∉ D)) c),initial,
    Fintype.sum_prod_type]
  unfold active
  rw [sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  have hp : i ∈ D → (i,false) ∉ S := fun hi hs => h.exclusive hs hi
  have hskip : skips c i = c (tip _ (i,false)) (third n i) +
      ∑ t : Fin n, c (i,t.succ.castSucc.castSucc) (i,t.succ.succ.succ) := by
    rw [skips,Fin.sum_univ_succ]
    rfl
  have hstep : steps c i = c (tip _ (i,false)) (inner n (i,false)) +
      (c (inner n (i,false)) (third n i) +
        ∑ t : Fin n, c (i,t.succ.succ.castSucc) (i,t.succ.succ.succ)) := by
    rw [steps,Fin.sum_univ_succ,Fin.sum_univ_succ]
    rfl
  have he : (site n R i) = ![tip _ (R (i,false)),tip _ (i,false),third n i,inner n (i,false)] :=
    rfl
  by_cases hd : i ∈ D
  · simp [hd,hp hd,hskip,tailEdge,pairPrice,he,hs (tip _ (R (i,false))),hs (third n i)]
    ring
  · by_cases hl : (i,false) ∈ S <;>
      simp [hd,hl,hstep,tailEdge,pairPrice,he,hs (tip _ (R (i,false))),hs (third n i)] <;> ring

/-- Only changes at the active lower ends affect the reference cost. -/
theorem Selection.cost (h : Selection R D S) (d : I → Bool)
    (c : City I (n+2) → City I (n+2) → ℝ) (hs : ∀ u v, c u v = c v u) :
    pairedCost (fun i : ↥(active D S) => site n R i.val) (fixedEdge n R D S)
      (fun i => d i.val) c =
    initial R D S c + ∑ i, ((if i ∈ active D S ∧ d i then change R c i else 0) -
      (if (i,false) ∈ S then change R c i else 0)) := by
  rw [← reference_cost h c hs,← sub_eq_iff_eq_add',pairedCost,pairedCost,
    add_sub_add_left_eq_sub,← sum_sub_distrib,sum_coe_sort (active D S)
      (fun i => pairPrice (site n R i) (d i) c - pairPrice (site n R i) (decide (i ∉ D)) c)]
  unfold active
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ D
  · have hn : (i,false) ∉ S := fun hp => h.exclusive hp hi
    cases hd : d i <;> simp [hi,hn,hd,change]
  · cases hd : d i <;> by_cases hp : (i,false) ∈ S <;> simp [hi,hp,hd,change]

omit [Fintype I] [DecidableEq I] in
private theorem step_degrees (w : City I (n+2) → ℝ) (i : I) :
    steps (fun u v => w u + w v) i + (w (tip _ (i,false)) + w (tip _ (i,true))) =
      2 * ∑ t, w (i,t) := by
  rw [steps,sum_add_distrib,two_mul]
  conv_rhs =>
    lhs
    rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    rhs
    rw [Fin.sum_univ_succ]
  simp only [tip,if_true,Bool.false_eq_true,if_false]
  ring

omit [Fintype I] [DecidableEq I] in
private theorem skip_degrees (w : City I (n+2) → ℝ) (i : I) :
    skips (fun u v => w u + w v) i + (w (tip _ (i,false)) + w (inner n (i,false))) +
      (w (tip _ (i,true)) + w (inner n (i,true))) = 2 * ∑ t, w (i,t) := by
  rw [skips,sum_add_distrib,two_mul]
  conv_rhs =>
    lhs
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  conv_rhs =>
    rhs
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [tip,inner,if_true,Bool.false_eq_true,if_false]
  ring

private theorem cap_degrees (h : Selection R D S) (w : City I (n+2) → ℝ) :
    (∑ p, ((if p ∈ S then w (tip _ p) + w (tip _ (R p)) else 0) +
      if p.1 ∈ D then w (inner n p) + w (tip _ (R p)) else 0)) =
      ∑ p, (w (tip _ p) + if p.1 ∈ D then w (inner n p) else 0) := by
  let a (p : I × Bool) := if p ∈ S then w (tip _ p) else 0
  have he (p : I × Bool) :
      ((if p ∈ S then w (tip _ p) + w (tip _ (R p)) else 0) +
        if p.1 ∈ D then w (inner n p) + w (tip _ (R p)) else 0) =
      a p - a (R p) + w (tip _ (R p)) + if p.1 ∈ D then w (inner n p) else 0 := by
    have hc := h.count p
    by_cases h₁ : p ∈ S <;> by_cases h₂ : R p ∈ S <;> by_cases h₃ : p.1 ∈ D <;>
      norm_num [a,h₁,h₂,h₃] at hc ⊢
    ring
  simp only [he,sum_add_distrib,sum_sub_distrib,Equiv.sum_comp R a,
    Equiv.sum_comp R (fun p => w (tip _ p)),sub_self,zero_add]

theorem Selection.degrees (h : Selection R D S) (d : ↥(active D S) → Bool)
    (w : City I (n+2) → ℝ) :
    pairedCost (fun i : ↥(active D S) => site n R i.val) (fixedEdge n R D S) d
      (fun u v => w u + w v) = 2 * ∑ v, w v := by
  have he := reference_cost h (fun u v => w u + w v) (fun _ _ => add_comm _ _)
  simp only [pairedCost,pairPrice_potential] at he ⊢
  rw [he,initial,cap_degrees h w,Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  by_cases hi : i ∈ D
  · simp only [hi,if_true]
    linarith [skip_degrees w i]
  · simp only [hi,if_false,add_zero]
    linarith [step_degrees w i]

#print axioms Selection.degrees
#print axioms Selection.cost

end
end RailBridge.Subdivision.Triangles
