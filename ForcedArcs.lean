import RailTriples

/-!
# The directions forced by a doubled path

A vertex cannot send two arcs to the same head. A doubled edge therefore
has one arc in each direction. Only the arcs between tips can vary.
-/

namespace FractionalCuts

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem arm_entry (a b : V → V) (u v : V) :
    (∑ i, (edgeInd u v i (a i) + edgeInd u v i (b i))) =
      ((if a u = v then 1 else 0) + if b u = v then 1 else 0) +
      ((if a v = u then 1 else 0) + if b v = u then 1 else 0) := by
  simp only [edgeInd,ite_and,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  ring

/-- A mutual pair in one orientation is mutual in each other orientation
with distinct heads and the same undirected edge counts. -/
theorem mutual_forced {a b f g : V → V} (hd : ∀ i, f i ≠ g i)
    (he : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      (∑ i, (c i (f i) + c i (g i))) = ∑ i, (c i (a i) + c i (b i)))
    {u v : V} (hu : a u = v ∨ b u = v) (hv : a v = u ∨ b v = u) :
    (f u = v ∨ g u = v) ∧ (f v = u ∨ g v = u) := by
  have h := he (edgeInd u v) (edgeInd_symm u v)
  rw [arm_entry,arm_entry] at h
  have hlo (i j : V) (hi : a i = j ∨ b i = j) :
      (1 : ℝ) ≤ (if a i = j then 1 else 0) + if b i = j then 1 else 0 := by
    split_ifs <;> first | norm_num; done | tauto
  have hhi (i j : V) :
      (if f i = j then 1 else 0) + (if g i = j then 1 else 0) ≤ (1 : ℝ) := by
    split_ifs with h₁ h₂
    · exact (hd i (h₁.trans h₂.symm)).elim
    all_goals norm_num
  constructor
  · by_contra! hn
    rw [if_neg hn.1,if_neg hn.2] at h
    linarith [hlo u v hu,hlo v u hv,hhi v u]
  · by_contra! hn
    rw [if_neg hn.1,if_neg hn.2] at h
    linarith [hlo u v hu,hlo v u hv,hhi u v]

end FractionalCuts

namespace RailBridge.Subdivision.Triangles

open Finset FractionalCuts

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {f g : City I (n+2) → City I (n+2)}

omit [Fintype I] [DecidableEq I] in
private theorem second_head (i : City I (n+2)) (v : City I (n+2)) (h : f i = v ∨ g i = v) :
    ∃ w, s(f i,g i) = s(v,w) := by
  rcases h with h|h
  · exact ⟨g i,by rw [h]⟩
  exact ⟨f i,by rw [h,Sym2.eq_swap]⟩

/-- At interior cities both heads are fixed. Each tip has one other head. -/
theorem forced_steps (hd : ∀ i, f i ≠ g i)
    (he : ∀ c : City I (n+2) → City I (n+2) → ℝ, (∀ u v, c u v = c v u) →
      (∑ i, (c i (f i) + c i (g i))) = ∑ i, (c i (rise R i) + c i (fall R i))) :
    (∀ i (t : Fin (n+1)), let v : City I (n+2) := (i,t.castSucc.succ)
      s(f v,g v) = s(rise R v,fall R v)) ∧
    ∃ w : I × Bool → City I (n+2), ∀ p, s(f (tip _ p),g (tip _ p)) = s(inner n p,w p) := by
  have h (i : I) (t : Fin (n+2)) :=
    mutual_forced hd he (.inl (rise_cast R i t)) (.inr (fall_succ R i t))
  constructor
  · intro i t v
    have hl := (h i t.castSucc).2
    have hr := (h i t.succ).1
    rw [Fin.succ_castSucc] at hl
    dsimp [v]
    rw [fall_succ,Fin.succ_castSucc,rise_cast]
    have hne : (i,t.castSucc.castSucc) ≠ (i,t.succ.succ) := by simp [Fin.ext_iff]; omega
    rw [Sym2.eq_iff]
    rcases hl with hl|hl <;> rcases hr with hr|hr
    · exact (hne (hl.symm.trans hr)).elim
    · exact .inr ⟨hl,hr⟩
    · exact .inl ⟨hr,hl⟩
    exact (hne (hl.symm.trans hr)).elim
  have hh (p : I × Bool) : ∃ w, s(f (tip _ p),g (tip _ p)) = s(inner n p,w) := by
    apply second_head
    obtain ⟨i,b⟩ := p
    cases b
    · exact (h i 0).1
    exact (h i (Fin.last _)).2
  exact Classical.axiomOfChoice hh

omit [Fintype I] [DecidableEq I] in
theorem tip_heads (n : ℕ) (R : Equiv.Perm (I × Bool)) (p : I × Bool) :
    s(rise R (tip (n+2) p),fall R (tip (n+2) p)) = s(inner n p,tip _ (R p)) := by
  obtain ⟨i,b⟩ := p
  cases b
  · change s(rise R (i,(0 : Fin (n+2)).castSucc),fall R (i,0)) = _
    rw [rise_cast]
    simp [fall,inner]
  change s(rise R (i,Fin.last _),fall R (i,(Fin.last (n+1)).succ)) = _
  rw [fall_succ,Sym2.eq_swap]
  simp [rise,inner]

omit [Fintype I] [DecidableEq I] in
private theorem sum_pair (c : City I (n+2) → ℝ) {a b x y : City I (n+2)}
    (h : s(a,b) = s(x,y)) : c a + c b = c x + c y := by
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact add_comm _ _

/-- The free arcs have exactly the undirected counts of the cap. -/
theorem cap_arcs (hd : ∀ i, f i ≠ g i)
    (he : ∀ c : City I (n+2) → City I (n+2) → ℝ, (∀ u v, c u v = c v u) →
      (∑ i, (c i (f i) + c i (g i))) = ∑ i, (c i (rise R i) + c i (fall R i))) :
    ∃ w : I × Bool → City I (n+2),
      (∀ p, s(f (tip _ p),g (tip _ p)) = s(inner n p,w p)) ∧
      ∀ c : City I (n+2) → City I (n+2) → ℝ, (∀ u v, c u v = c v u) →
        (∑ p, c (tip _ p) (w p)) = ∑ p, c (tip _ p) (tip _ (R p)) := by
  obtain ⟨hi,w,hw⟩ := forced_steps hd he
  refine ⟨w,hw,fun c hs => ?_⟩
  let d (v : City I (n+2)) := c v (f v) + c v (g v) - (c v (rise R v) + c v (fall R v))
  have hmid (i : I) (t : Fin (n+1)) : d (i,t.castSucc.succ) = 0 :=
    sub_eq_zero.mpr (sum_pair (c _) (hi i t))
  have htip (p : I × Bool) :
      d (tip _ p) = c (tip _ p) (w p) - c (tip _ p) (tip _ (R p)) := by
    unfold d
    rw [sum_pair (c _) (hw p),sum_pair (c _) (tip_heads n R p)]
    ring
  have hsum (i : I) : (∑ t, d (i,t)) = ∑ b : Bool, d (tip _ (i,b)) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc,Fintype.sum_bool]
    simp only [hmid,sum_const_zero,zero_add,tip,if_true,Bool.false_eq_true,if_false]
    exact add_comm _ _
  have hz : (∑ v, d v) = 0 := by simp only [d,sum_sub_distrib,he c hs,sub_self]
  rw [Fintype.sum_prod_type] at hz
  simp_rw [hsum,htip] at hz
  rw [← Fintype.sum_prod_type (fun p => c (tip _ p) (w p) - c (tip _ p) (tip _ (R p))),
    sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz

#print axioms cap_arcs

end RailBridge.Subdivision.Triangles
