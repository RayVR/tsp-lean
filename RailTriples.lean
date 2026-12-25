import HalfIntegralProjection
import RailOdd

/-!
# Integral triples on paths between cycles

Use each path edge in both directions. Direct the edges of each cap in cyclic order.
Every city now has a neighbor with arcs in both directions. This local condition
makes the orientation survive any one vertex deletion.
-/

namespace FractionalCuts

open Finset CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V]

/-- In an orientation of the doubled point, a mutual neighbor at each vertex
suffices for the deletion condition. -/
theorem exits_of_mutual {x : V → V → ℝ} (hx : SubtourFeasible x) (f g : V → V)
    (hcost : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      ∑ i, (c i (f i) + c i (g i)) = 2 * objective c x)
    (hmut : ∀ r, ∃ a, (f r = a ∨ g r = a) ∧ (f a = r ∨ g a = r)) :
    (∀ v, (univ.filter fun i => f i = v).card +
      (univ.filter fun i => g i = v).card = 2) ∧
    (∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
      ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r)) := by
  have hsum (p : V → ℝ) :
      (∑ i, (p (f i) + p (g i))) = 2 * ∑ i, p i := by
    have h := hcost (fun i j => p i + p j) (fun _ _ => add_comm _ _)
    rw [objective_potential hx.symm hx.row_sum] at h
    simp only [sum_add_distrib] at h ⊢
    linarith
  have hin (r) : ∑ i, ((if f i = r then 1 else 0) + (if g i = r then 1 else 0)) = (2 : ℝ) := by
    simpa using hsum (fun i => if i = r then 1 else 0)
  refine ⟨fun v => ?_,?_⟩
  · have h := hin v
    rw [sum_add_distrib,sum_boole,sum_boole] at h
    exact_mod_cast h
  let out (S : Finset V) (i : V) := if i ∈ S then
    (if f i ∈ S then 0 else 1) + (if g i ∈ S then 0 else 1) else (0 : ℝ)
  have hlo (S : Finset V) (hs : S.Nonempty) (ht : S ≠ univ) :
      2 ≤ ∑ i, out S i := by
    let p (i : V) := if i ∈ S then (1 : ℝ) else 0
    have he (i) : 2 * out S i = delta S i (f i) + delta S i (g i) +
        2 * p i - (p (f i) + p (g i)) := by
      by_cases hi : i ∈ S <;> by_cases hf : f i ∈ S <;> by_cases hg : g i ∈ S <;>
        norm_num [delta,out,p,hi,hf,hg]
    have h : 2 * ∑ i, out S i = 2 * cutWeight x S := by
      rw [mul_sum]
      simp_rw [he]
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,hsum,hcost _ (delta_symm S),
        objective_delta hx.symm]
      ring
    linarith [hx.subtour S hs ht]
  intro r S hs ht
  by_contra! h
  have hr : r ∉ S := fun h => (mem_erase.mp (ht.1 h)).1 rfl
  have hproper : insert r S ≠ univ := by
    intro he
    apply ht.2
    rw [← he,erase_insert hr]
  have hclosed (i) (hi : i ∈ S) : f i ∈ insert r S ∧ g i ∈ insert r S := by
    have := h i hi
    simp only [mem_insert]
    tauto
  have ho : f r ∉ S ∧ g r ∉ S := by
    have he (i) : out (insert r S) i = if i = r then out (insert r S) r else 0 := by
      by_cases hi : i = r
      · simp [hi]
      by_cases hm : i ∈ S
      · obtain ⟨hf,hg⟩ := hclosed i hm
        simp only [out,if_pos hf,if_pos hg,if_neg hi,add_zero,ite_self]
      · simp [out,hi,hm]
    have hl := hlo _ (insert_nonempty r S) hproper
    rw [sum_congr rfl (fun i _ => he i),sum_ite_eq',if_pos (mem_univ _)] at hl
    by_cases hf : f r ∈ S <;> by_cases hg : g r ∈ S <;>
      simp [out,hf,hg] at hl ⊢ <;> norm_num at hl <;> split_ifs at hl <;> norm_num at hl
  obtain ⟨a,har,hra⟩ := hmut r
  have ha : a ∉ S := har.elim (fun he => he ▸ ho.1) (fun he => he ▸ ho.2)
  have hle : (∑ i, (out S i + if i = a then 1 else 0)) ≤
      ∑ i, ((if f i = r then 1 else 0) + (if g i = r then 1 else 0)) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i = a
    · subst i
      rcases hra with h' | h' <;> simp [out,ha,h'] <;> split <;> norm_num
    by_cases hm : i ∈ S
    · obtain ⟨hf,hg⟩ := hclosed i hm
      simp only [mem_insert] at hf hg
      simp only [out,if_pos hm,if_neg hi]
      split_ifs <;> first | norm_num1; done | tauto
    · simp only [out,if_neg hi,if_neg hm]
      split_ifs <;> norm_num
  rw [hin,sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)] at hle
  linarith [hlo S hs (fun he => hr (he.symm ▸ mem_univ r))]

end FractionalCuts

namespace RailBridge.Subdivision.Triangles

open Finset FractionalCuts

variable {I : Type} {n : ℕ} {R : Equiv.Perm (I × Bool)}

/-- The neighbor of a tip on a path of length `n+2`. -/
def inner (n : ℕ) (p : I × Bool) : City I (n+2) :=
  (p.1, if p.2 then (Fin.last (n+1)).castSucc else (0 : Fin (n+2)).succ)

/-- Follow the path toward its upper tip, then follow the cap. -/
def rise (R : Equiv.Perm (I × Bool)) (v : City I (n+2)) : City I (n+2) :=
  Fin.lastCases (motive := fun _ => City I (n+2)) (tip _ (R (v.1,true)))
    (fun t => (v.1,t.succ)) v.2

/-- Follow the path toward its lower tip, then follow the cap. -/
def fall (R : Equiv.Perm (I × Bool)) (v : City I (n+2)) : City I (n+2) :=
  Fin.cases (motive := fun _ => City I (n+2)) (tip _ (R (v.1,false)))
    (fun t => (v.1,t.castSucc)) v.2

private theorem rise_cast (R : Equiv.Perm (I × Bool)) (i : I) (t : Fin (n+2)) :
    rise R (i,t.castSucc) = (i,t.succ) := by simp only [rise,Fin.lastCases_castSucc]

private theorem fall_succ (R : Equiv.Perm (I × Bool)) (i : I) (t : Fin (n+2)) :
    fall R (i,t.succ) = (i,t.castSucc) := by simp only [fall,Fin.cases_succ]

theorem rise_fall_distinct (hR : ∀ p, p.1 ≠ (R p).1) (v : City I (n+2)) :
    v ≠ rise R v ∧ v ≠ fall R v ∧ rise R v ≠ fall R v := by
  obtain ⟨i,t⟩ := v
  induction t using Fin.cases with
  | zero =>
    have h : i ≠ (R (i,false)).1 := hR (i,false)
    rw [show rise R (i,(0 : Fin (n+3))) = _ from rise_cast R i (0 : Fin (n+2))]
    simp [fall,tip,h]
  | succ t =>
    induction t using Fin.lastCases with
    | last =>
      have h : i ≠ (R (i,true)).1 := hR (i,true)
      rw [fall_succ]
      simp [rise,tip,h,h.symm,Fin.ext_iff]
    | cast t =>
      rw [fall_succ,Fin.succ_castSucc,rise_cast]
      simp [Fin.ext_iff]
      omega

private theorem mutual_neighbor (R : Equiv.Perm (I × Bool)) (v : City I (n+2)) :
    ∃ a, (rise R v = a ∨ fall R v = a) ∧ (rise R a = v ∨ fall R a = v) := by
  obtain ⟨i,t⟩ := v
  induction t using Fin.lastCases with
  | last =>
    refine ⟨(i,(Fin.last (n+1)).castSucc),.inr ?_,.inl ?_⟩
    · exact fall_succ R i (Fin.last (n+1))
    · exact rise_cast R i (Fin.last (n+1))
  | cast t =>
    exact ⟨(i,t.succ),.inl (rise_cast R i t),.inr (fall_succ R i t)⟩

/-- Cost of the consecutive pairs of a path. -/
def steps {A : Type} [AddCommMonoid A] (c : City I (n+2) → City I (n+2) → A) (i : I) : A :=
  ∑ t : Fin (n+2), c (i,t.castSucc) (i,t.succ)

/-- Cost of the pairs at distance two on a path. -/
def skips {A : Type} [AddCommMonoid A] (c : City I (n+2) → City I (n+2) → A) (i : I) : A :=
  ∑ t : Fin (n+1), c (i,t.castSucc.castSucc) (i,t.succ.succ)

variable [Fintype I]

theorem arm_cost {r : City I (n+2)} {x : City I (n+2) → City I (n+2) → ℝ}
    (hv : Value r R x) (c : City I (n+2) → City I (n+2) → ℝ) (hs : ∀ i j, c i j = c j i) :
    ∑ v, (c v (rise R v) + c v (fall R v)) = 2 * objective c x := by
  have he (i) : (∑ t, (c (i,t) (rise R (i,t)) + c (i,t) (fall R (i,t)))) =
      2 * steps c i + ∑ b : Bool, c (tip _ (i,b)) (tip _ (R (i,b))) := by
    rw [sum_add_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ
      (fun t => c (i,t) (fall R (i,t))),Fintype.sum_bool]
    have hrev (t : Fin (n+2)) : c (i,t.succ) (i,t.castSucc) = c (i,t.castSucc) (i,t.succ) := hs _ _
    simp only [rise,fall,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.cases_zero,
      Fin.cases_succ,hrev,steps,tip,if_true,Bool.false_eq_true,if_false]
    ring
  rw [Fintype.sum_prod_type,hv c hs]
  simp only [he,sum_add_distrib,← mul_sum,portSum,portCity_rails,rails,line_ofFn,
    steps,Fintype.sum_prod_type]
  ring

theorem shortcut_cost (R : Equiv.Perm (I × Bool))
    (c : City I (n+2) → City I (n+2) → ℝ) (hs : ∀ i j, c i j = c j i) :
    (∑ v, c (rise R v) (fall R v)) = (∑ i, skips c i) +
      ∑ p, c (inner n p) (tip _ (R p)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc,Fintype.sum_bool]
  have hmid (t : Fin (n+1)) :
      c (rise R (i,t.castSucc.succ)) (fall R (i,t.castSucc.succ)) =
        c (i,t.castSucc.castSucc) (i,t.succ.succ) := by
    rw [fall_succ,Fin.succ_castSucc,rise_cast,hs]
  have h0 : rise R (i,(0 : Fin (n+3))) = inner n (i,false) := by
    exact rise_cast R i (0 : Fin (n+2))
  have hend : rise R (i,(Fin.last (n+1)).succ) = tip _ (R (i,true)) := by
    simp [rise]
  simp only [hmid,h0,hend]
  simp only [fall,Fin.cases_succ,Fin.cases_zero,skips]
  rw [hs (tip _ (R (i,true)))]
  simp only [inner,if_true,Bool.false_eq_true,if_false]
  ac_rfl

variable [DecidableEq I]

/-- The edge counts come from one feasible integral triple system.
Any packing of those counts gives the same number of walks on the paths and caps. -/
theorem rail_triples (hR : ∀ p, p.1 ≠ (R p).1)
    {r : City I (n+2)} {x : City I (n+2) → City I (n+2) → ℝ}
    (hx : SubtourFeasible x) (hv : Value r R x) :
    ∃ (U : City I (n+2) → City I (n+2) → City I (n+2) → ℝ)
      (m : City I (n+2) → City I (n+2) → City I (n+2) → ℕ),
      TripleWeights U ∧ TripleCounts 1 m ∧ (∀ i j l, 3 * U i j l = m i j l) ∧
      (∀ c, (∀ i j, c i j = c j i) →
        3 * objective c (used U) = (∑ i, (2 * steps c i + skips c i)) +
          ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p)))) ∧
      ∀ a k, Packed a k (fun i j l => k * m i j l) → WalkBudget x k := by
  obtain ⟨hd,he⟩ := exits_of_mutual hx (rise R) (fall R) (arm_cost hv) (mutual_neighbor R)
  have ht := directed_triples_weights (rise R) (fall R) (rise_fall_distinct hR) hd he
  have ho := directed_triples_objective (rise R) (fall R) (rise_fall_distinct hR) hd he
  choose m hm using directed_integral (rise (n := n) R) (fall R)
  refine ⟨_,m,ht,ht.counts (by decide) (by simpa using hm),hm,?_,?_⟩
  · intro c hs
    rw [ho c hs,sum_add_distrib,arm_cost hv c hs,shortcut_cost R c hs,hv c hs]
    simp only [portSum,portCity_rails,rails,line_ofFn,steps,sum_add_distrib,← mul_sum]
    ring
  intro a k hp
  exact hp.walk_budget (rail_card r (by omega)) (rise R) (fall R) (fun i => (rise_fall_distinct hR i).2.2)
    (triangle_counts ht hm _ _ ho) hx (arm_cost hv)

#print axioms FractionalCuts.exits_of_mutual
#print axioms rail_triples

end RailBridge.Subdivision.Triangles
