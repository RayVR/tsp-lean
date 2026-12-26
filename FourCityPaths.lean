import PathPairs

/-!
# Open paths on four cities with prescribed endpoint probabilities

For each matched pair, specify the probability that each city supplies the
next edge. The selected cities form a second matching. Each new edge gives
one path on four cities.
-/

namespace PathMinimum

open Finset FractionalCuts TSPRealTours

noncomputable section
variable {V B : Type} {m : V → V}

/-- The two ends of each nontrivial path, in path order. -/
def ends (P : List (List V)) : List V :=
  P.flatMap fun l => l.take 1 ++ l.reverse.take 1

def arrange (m : V → V) (M : List (V × V)) : List (List V) :=
  M.map fun e => [m e.1,e.1,e.2,m e.2]

private theorem arrange_cost (hm : Function.Involutive m)
    (c : V → V → ℝ) (cs : ∀ u v, c u v = c v u) (M : List (V × V)) :
    2 * ((arrange m M).map (listCost c)).sum =
      2 * edgeSum c M + ((arrange m M).flatten.map fun v => c v (m v)).sum := by
  induction M with
  | nil => simp [arrange]
  | cons e M ih =>
    obtain ⟨u,v⟩ := e
    rw [show arrange m ((u,v)::M) = [m u,u,v,m v] :: arrange m M from rfl]
    simp [listCost,hm _,cs (m u) u,cs (m v) v] at ih ⊢
    linarith

variable [DecidableEq V]

private theorem arrange_counts (hm : Function.Involutive m) (M : List (V × V)) (v : V) :
    (arrange m M).flatten.count v = edgeSum (hits v) M + edgeSum (hits (m v)) M ∧
      (ends (arrange m M)).count v = edgeSum (hits (m v)) M := by
  have h (w : V) : m w = v ↔ w = m v := by
    constructor <;> intro hw
    · rw [← hw,hm]
    rw [hw,hm]
  induction M with
  | nil => simp [arrange,ends]
  | cons e M ih =>
    obtain ⟨u,w⟩ := e
    rw [show arrange m ((u,w)::M) = [m u,u,w,m w] :: arrange m M from rfl]
    have he : ends ([m u,u,w,m w] :: arrange m M) = m u :: m w :: ends (arrange m M) := rfl
    rw [he]
    simp [List.count_cons,ih.1,ih.2,h,hits]
    omega

private theorem label_count [DecidableEq B] {b : V → B}
    (hn : ∀ v, m v ≠ v) (he : ∀ w v, b w = b v ↔ w = v ∨ w = m v)
    (T : List V) (v : V) : (T.map b).count (b v) = T.count v + T.count (m v) := by
  induction T with
  | nil => simp
  | cons w T ih =>
    by_cases h : w = v
    · subst w
      simp [List.count_cons,ih,(hn v).symm,add_right_comm]
    simp [List.count_cons,h,he,ih,add_assoc]

variable [Fintype V] {k : ℕ}

private theorem arrange_partition (hcard : Fintype.card V = 4 * k)
    {M : List (V × V)} (hc : ∀ v, (arrange m M).flatten.count v = 1) :
    Partition (arrange m M) k 4 := by
  have hnd := List.nodup_iff_count_le_one.mpr fun v => (hc v).le
  have hall : ∀ v, v ∈ (arrange m M).flatten := fun v =>
    List.count_pos_iff.mp (by rw [hc]; decide)
  have hl : (arrange m M).flatten.length = 4 * k := by
    rw [← List.toFinset_card_of_nodup hnd,
      show (arrange m M).flatten.toFinset = univ by ext; simp [hall],card_univ,hcard]
  have he : (arrange m M).map List.length = List.replicate M.length 4 := by
    simp [arrange,Function.comp_def,List.map_const']
  rw [List.length_flatten,he,List.sum_replicate,smul_eq_mul] at hl
  exact ⟨by rw [he,show M.length = k by omega],hnd,hall⟩

omit [DecidableEq V] in
private theorem cost_partition (hm : Function.Involutive m)
    {M : List (V × V)} (hP : Partition (arrange m M) k 4)
    (c : V → V → ℝ) (cs : ∀ u v, c u v = c v u) :
    ((arrange m M).map (listCost c)).sum =
      edgeSum c M + (∑ v, c v (m v)) / 2 := by
  have hperm : (arrange m M).flatten.Perm (univ : Finset V).toList :=
    (List.perm_ext_iff_of_nodup hP.2.1 (nodup_toList _)).mpr (fun v => by simp [hP.2.2 v])
  have hc := arrange_cost hm c cs M
  rw [(hperm.map fun v => c v (m v)).sum_eq] at hc
  simp at hc
  linarith

/-- An arbitrary matching can form the two outside edges of each path.
The probability a city supplies a middle edge can range from half the old
pair weight to one minus half that weight. -/
theorem law_of_pairs {x : V → V → ℝ} {a : V → ℝ}
    (hcard : Fintype.card V = 4 * k) (hx : SubtourFeasible x)
    (hm : Function.Involutive m) (hn : ∀ v, m v ≠ v)
    (hu : ∀ v, a v + a (m v) = 1) (hl : ∀ v, x v (m v) ≤ 2 * a v) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (P : I → List (List V)),
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Partition (P i) k 4) ∧
      (∀ v, (∑ i, p i * ((ends (P i)).count v : ℝ)) = a (m v)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        ∑ i, p i * ((P i).map (listCost c)).sum ≤
          objective c x / 2 + (∑ v, c v (m v) * (1 - x v (m v) / 2)) / 2 := by
  obtain ⟨B,hB,dB,b,ho,he,hb⟩ := pair_labels hm hn
  have ha (v : V) : 0 ≤ a v := by linarith [hl v,hx.nonneg v (m v)]
  have ht (j) : (∑ v, if b v = j then a v else 0) = 1 := by
    obtain ⟨v,rfl⟩ := ho j
    rw [← sum_filter,show univ.filter (fun w => b w = b v) = {v,m v} by ext; simp [he],
      sum_pair (hn v).symm,hu]
  have hd (v : V) : offPairs m x v v = 0 := by simp [offPairs,hx.diag_zero]
  have hnon (v w : V) : 0 ≤ offPairs m x v w := by
    unfold offPairs
    split
    · exact le_rfl
    exact hx.nonneg v w
  have hbm (v : V) : b (m v) = b v := (he _ _).mpr (.inr rfl)
  have hev : Even (Fintype.card B) := ⟨k,by omega⟩
  obtain ⟨I,hI,p,M,T,hp,h1,hT,hh,hprob,hcost⟩ :=
    selector_law b ha ht (offPairs_symm hm hx.symm) hd hnon (pair_terminals hm hbm hev hx ha ht hl)
  have hP (i : I) : Partition (arrange m (M i)) k 4 := by
    apply arrange_partition hcard
    intro v
    rw [(arrange_counts hm (M i) v).1,hh,hh,← label_count hn he,hT]
  refine ⟨I,hI,p,fun i => arrange m (M i),hp,h1,hP,?_,?_⟩
  · intro v
    simp_rw [fun i => (arrange_counts hm (M i) v).2,hh,hprob]
  · intro c cs cd ct
    simp_rw [fun i => cost_partition hm (hP i) c cs,mul_add,sum_add_distrib,← sum_mul,h1]
    have hw (v : V) : c v (m v) * (1 - x v (m v) / 2) =
        c v (m v) - c v (m v) * x v (m v) / 2 := by ring
    simp_rw [hw,sum_sub_distrib,← sum_div]
    linarith [hcost c cs cd ct,offPairs_value m x c]

#print axioms law_of_pairs

end
end PathMinimum
