import CountedCenters
import CutObjectives
import TripleStrength

/-!
# A subtour point from two assignments on triples

Each assignment omits one vertex of each triple and selects the opposite edge.
Two assignments may omit the same vertex in one triple.
Use the side of a cut without this vertex. For each triple across the cut,
the number of crossings is no smaller than the number of omissions on that side.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- The edge opposite a specified vertex of a triple. -/
def oppositeEdge (T : Finset V) (v a b : V) : ℝ :=
  if a ≠ b ∧ a ∈ T.erase v ∧ b ∈ T.erase v then 1 else 0

omit [Fintype V] in
theorem oppositeEdge_symm (T : Finset V) (v a b : V) :
    oppositeEdge T v a b = oppositeEdge T v b a := by
  simp only [oppositeEdge, ne_comm (a := a) (b := b), and_comm]

omit [Fintype V] in
theorem oppositeEdge_pair {T : Finset V} {v a b : V} (hab : a ≠ b)
    (ht : T.erase v = {a,b}) : oppositeEdge T v = edgeInd a b := by
  funext i j
  simp only [oppositeEdge,ht,mem_insert,mem_singleton,edgeInd]
  by_cases hi : i = a
  · subst i
    simp [hab,Ne.symm hab]
    split_ifs <;> norm_num <;> aesop
  by_cases hb : i = b
  · subst i
    simp [hab,Ne.symm hab]
    split_ifs <;> norm_num <;> aesop
  simp [hi,hb]

omit [Fintype V] in
theorem opposite_pair {T : Finset V} (ht : T.card = 3) {v : V} (hv : v ∈ T) :
    ∃ a b, a ≠ b ∧ T.erase v = {a,b} :=
  card_eq_two.mp (by rw [card_erase_of_mem hv,ht])

private theorem singleton_price {T : Finset V} (ht : T.card = 3)
    {v : V} (hv : v ∈ T) (x : V) :
    objective (oppositeEdge T v) (delta {x}) =
      (if x ∈ T then 1 else 0) - (if v = x then 1 else 0) := by
  obtain ⟨a,b,hab,ht'⟩ := opposite_pair ht hv
  rw [oppositeEdge_pair hab ht',objective_edge_value (delta_symm _)]
  have h : x ∈ T.erase v ↔ x = a ∨ x = b := by simp [ht']
  rw [mem_erase] at h
  simp only [delta,mem_singleton]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxv : v = x <;>
    by_cases hxt : x ∈ T <;> simp_all [eq_comm]

private theorem opposite_cross {T : Finset V} (ht : T.card = 3)
    (S : Finset V) {v w : V} (hv : v ∈ T) (hw : w ∈ T) (hd : v = w → v ∉ S) :
    (if v ∈ S then 1 else 0) + (if w ∈ S then 1 else 0) ≤
    objective (oppositeEdge T v) (delta S) + objective (oppositeEdge T w) (delta S) +
      2 * (if T ⊆ S then 1 else 0) := by
  by_cases h : v = w
  · subst w
    obtain ⟨a,b,hab,he⟩ := opposite_pair ht hv
    rw [oppositeEdge_pair hab he,objective_edge_value (delta_symm _),if_neg (hd rfl)]
    unfold delta
    split_ifs <;> norm_num
  have hw' := mem_erase.mpr ⟨Ne.symm h,hw⟩
  have hcard : ((T.erase v).erase w).card = 1 := by
    rw [card_erase_of_mem hw',card_erase_of_mem hv,ht]
  obtain ⟨u,hu⟩ := card_eq_one.mp hcard
  have hm : u ∈ (T.erase v).erase w := by simp [hu]
  obtain ⟨huw,huv,_⟩ := (show u ≠ w ∧ u ≠ v ∧ u ∈ T by simpa using hm)
  have h1 : T.erase v = {w,u} := by rw [← hu,insert_erase hw']
  have h2 : T = {v,w,u} := by rw [← h1,insert_erase hv]
  have h3 : T.erase w = {v,u} := by
    ext x
    simp only [mem_erase,h2,mem_insert,mem_singleton]
    aesop
  rw [oppositeEdge_pair (Ne.symm huw) h1,oppositeEdge_pair (Ne.symm huv) h3,
    objective_edge_value (delta_symm _),objective_edge_value (delta_symm _)]
  by_cases hvs : v ∈ S <;> by_cases hws : w ∈ S <;> by_cases hus : u ∈ S <;>
    norm_num [delta,hvs,hws,hus,h2,insert_subset_iff]

/-- The mean is feasible if all common omissions use one vertex. -/
theorem assignment_mean (T : I → Finset V)
    (hthree : ∀ i, (T i).card = 3)
    (hdegree : ∀ v, (univ.filter fun i => v ∈ T i).card = 3)
    (hsparse : ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
      (univ.filter fun i => T i ⊆ S).card ≤ S.card - 2)
    (f g : I ≃ V) (hf : ∀ i, f i ∈ T i) (hg : ∀ i, g i ∈ T i)
    (r : V) (hd : ∀ i, f i = g i → f i = r) :
    ∃ x, SubtourFeasible x ∧ (∀ a b, ∃ n : ℕ, 2 * x a b = n) ∧
      (∀ a b, x a b ≠ 0 → ∃ i, a ∈ T i ∧ b ∈ T i) ∧ ∀ c : V → V → ℝ,
      2 * objective c x = (∑ i, objective (oppositeEdge (T i) (f i)) c) +
        ∑ i, objective (oppositeEdge (T i) (g i)) c := by
  let F (e : I ≃ V) := fun a b => ∑ i, oppositeEdge (T i) (e i) a b
  let x := fun a b => (1/2:ℝ) * (F f a b + F g a b)
  have hcost (c : V → V → ℝ) :
      2 * objective c x = (∑ i, objective (oppositeEdge (T i) (f i)) c) +
        ∑ i, objective (oppositeEdge (T i) (g i)) c := by
    have hsum (e : I ≃ V) :
        objective (F e) c = ∑ i, objective (oppositeEdge (T i) (e i)) c :=
      objective_sum c univ (fun i => oppositeEdge (T i) (e i))
    rw [objective_comm c]
    unfold x
    rw [objective_mul,objective_add,hsum,hsum]
    ring
  have hsymm (a b : V) : x a b = x b a := by
    simp only [x,F,oppositeEdge_symm _ _ a b]
  have hdeg (v : V) : degree x v = 2 := by
    have hs (e : I ≃ V) (h : ∀ i, e i ∈ T i) :
        (∑ i, objective (oppositeEdge (T i) (e i)) (delta {v})) = 2 := by
      simp_rw [singleton_price (hthree _) (h _)]
      rw [sum_sub_distrib,← sum_filter,← sum_filter]
      have heq : univ.filter (fun i => e i = v) = {e.symm v} := by
        ext i
        simp [Equiv.eq_symm_apply]
      norm_num [heq,hdegree]
    have hc := hcost (delta {v})
    rw [objective_delta hsymm,hs f hf,hs g hg] at hc
    unfold degree
    linarith
  have hside (S : Finset V) (hne : S.Nonempty) (hr : r ∉ S) : 2 ≤ cutWeight x S := by
    by_cases hsize : 2 ≤ S.card
    · have hproper : S ≠ univ := by rintro rfl; simp at hr
      have htotal := sum_le_sum (s := univ) (fun i _ =>
        opposite_cross (hthree i) S (hf i) (hg i) (fun h => hd i h ▸ hr))
      have hcount (e : I ≃ V) :
          (∑ i, if e i ∈ S then (1:ℝ) else 0) = S.card := by
        rw [e.sum_comp (fun v => if v ∈ S then (1:ℝ) else 0),← sum_filter]
        simp
      have hc := hcost (delta S)
      rw [objective_delta hsymm] at hc
      simp only [sum_add_distrib,← mul_sum,hcount] at htotal
      rw [← sum_filter] at htotal
      simp only [sum_const,nsmul_eq_mul,mul_one] at htotal
      have hslack : (((univ.filter fun i => T i ⊆ S).card : ℝ)) + 2 ≤ S.card := by
        exact_mod_cast (show (univ.filter fun i => T i ⊆ S).card + 2 ≤ S.card by
          have := hsparse S hsize hproper
          omega)
      linarith
    have hp := card_pos.mpr hne
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact (hdeg v).ge
  have hint (a b : V) : ∃ n : ℕ, 2 * x a b = n := by
    have hnat (e : I ≃ V) : ∃ n : ℕ, F e a b = n := by
      refine ⟨∑ i, if a ≠ b ∧ a ∈ (T i).erase (e i) ∧ b ∈ (T i).erase (e i)
        then 1 else 0, ?_⟩
      simp [F,oppositeEdge]
    obtain ⟨p,hp⟩ := hnat f
    obtain ⟨q,hq⟩ := hnat g
    refine ⟨p+q,?_⟩
    rw [Nat.cast_add,← hp,← hq]
    unfold x
    ring
  have hsup (a b : V) (h : x a b ≠ 0) : ∃ i, a ∈ T i ∧ b ∈ T i := by
    by_contra hn
    have hz (e : I ≃ V) : F e a b = 0 := sum_eq_zero fun i _ =>
      if_neg fun h => hn ⟨i,(mem_erase.mp h.2.1).2,(mem_erase.mp h.2.2).2⟩
    exact h (by simp [x,hz])
  refine ⟨x,⟨hsymm,?_,?_,hdeg,?_⟩,hint,hsup,hcost⟩
  · intro v
    simp [x,F,oppositeEdge]
  · intro a b
    have hn (e : I ≃ V) : 0 ≤ F e a b := by
      apply sum_nonneg
      intro i _
      unfold oppositeEdge
      split <;> norm_num
    exact mul_nonneg (by norm_num) (add_nonneg (hn f) (hn g))
  · intro S hne hproper
    by_cases hr : r ∈ S
    · rw [← cutWeight_compl hsymm]
      have hn : ¬ univ ⊆ S := fun h => hproper (Subset.antisymm (subset_univ _) h)
      obtain ⟨v,_,hv⟩ := not_subset.mp hn
      exact hside Sᶜ ⟨v,mem_compl.mpr hv⟩ (by simpa)
    exact hside S hne hr

#print axioms assignment_mean
end
end FractionalCuts
