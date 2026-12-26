import ClusterOrder
import CombPieces
import RailPoint
import SupportClosure

/-!
# A cyclic lift that preserves the denominator

Select edges of weight one in total at the root. Move their root ends to the next layer.
A layer between two different root colors contributes at least one to the cut.
-/

namespace RailBridge.Layers

open Finset FractionalCuts CutObjectives
noncomputable section

variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {x : V → V → ℝ} {r : V} {S : Finset V} {σ : Equiv.Perm I}

/-- The root end of a selected edge moves by one step. -/
def shift (σ : Equiv.Perm I) (r : V) (S : Finset V) (a b : V) : Equiv.Perm I :=
  if a = r ∧ b ∈ S then σ else Equiv.refl _

def point (σ : Equiv.Perm I) (r : V) (S : Finset V) (x : V → V → ℝ)
    (p q : I × V) : ℝ :=
  if (shift σ r S p.2 q.2).symm p.1 = (shift σ r S q.2 p.2).symm q.1
    then x p.2 q.2 else 0

def pin (σ : Equiv.Perm I) (r : V) (S : Finset V) (i : I) (a b : V) : I × V :=
  (shift σ r S a b i, a)

theorem point_symm (h : ∀ a b, x a b = x b a) (p q : I × V) :
    point σ r S x p q = point σ r S x q p := by
  unfold point
  simp only [h p.2 q.2,eq_comm (a := (shift σ r S p.2 q.2).symm p.1)]

variable [Fintype I] [Fintype V]

omit [Fintype V] in
private theorem slot (σ : Equiv.Perm I) (r : V) (S : Finset V) (x : V → V → ℝ)
    (f : I → ℝ) (i : I) (a b : V) :
    (∑ j, f j * point σ r S x (i,a) (j,b)) =
      f (shift σ r S b a ((shift σ r S a b).symm i)) * x a b := by
  let t := shift σ r S b a ((shift σ r S a b).symm i)
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp [point,t]
  intro j _ hj
  have h : (shift σ r S a b).symm i ≠ (shift σ r S b a).symm j := by
    intro he
    exact hj (by simp [t,he])
  simp [point,h]

/-- The lifted objective splits into one term per copy of the original edge set. -/
theorem point_value (σ : Equiv.Perm I) (r : V) (S : Finset V) (x : V → V → ℝ)
    (c : I × V → I × V → ℝ) :
    objective c (point σ r S x) =
      ∑ i, objective (fun a b => c (pin σ r S i a b) (pin σ r S i b a)) x := by
  unfold objective
  rw [← mul_sum]
  congr 1
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm, sum_comm (f := fun i a =>
    ∑ b, c (pin σ r S i a b) (pin σ r S i b a) * x a b)]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [show ∀ i, (∑ j, ∑ b, c (i,a) (j,b) * point σ r S x (i,a) (j,b)) =
    ∑ b, ∑ j, c (i,a) (j,b) * point σ r S x (i,a) (j,b) from fun _ => sum_comm]
  rw [sum_comm, sum_comm (f := fun i b =>
    c (pin σ r S i a b) (pin σ r S i b a) * x a b)]
  refine sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (shift σ r S a b)]
  refine sum_congr rfl fun i _ => ?_
  rw [slot σ r S x (fun j => c (shift σ r S a b i,a) (j,b))]
  simp [pin]

private theorem point_degree (hx : SubtourFeasible x) (p : I × V) :
    degree (point σ r S x) p = 2 := by
  rcases p with ⟨i,a⟩
  have hrow : ∑ q, point σ r S x (i,a) q = 2 := by
    rw [Fintype.sum_prod_type, sum_comm, ← hx.row_sum a]
    refine sum_congr rfl fun b _ => ?_
    simpa using slot σ r S x (fun _ => 1) i a b
  rw [← hrow, ← add_sum_erase _ _ (mem_univ (i,a))]
  simp only [degree, cutWeight, crossWeight, sum_singleton,
    show point σ r S x (i,a) (i,a) = 0 from by simp [point,hx.diag_zero],zero_add]
  congr 1
  ext q
  simp [eq_comm]

omit [Fintype I] in
private theorem mapped_cut (hx : SubtourFeasible x) (U : Finset (I × V)) (t : V → I × V)
    {a b : V} (h : decide (t a ∈ U) ≠ decide (t b ∈ U)) :
    2 ≤ objective (fun a b => delta U (t a) (t b)) x := by
  let T := univ.filter fun i => t i ∈ U
  have hf (i) : i ∈ T ↔ t i ∈ U := by simp [T]
  have hn : T.Nonempty := by
    by_contra h0
    have he (i) : t i ∉ U := fun hi => h0 ⟨i,(hf i).mpr hi⟩
    simp [he] at h
  have ht : T ≠ univ := by
    intro he
    have hall (i) : t i ∈ U := by rw [← hf,he]; simp
    simp [hall] at h
  have he : delta T = fun a b => delta U (t a) (t b) := by
    funext a b
    simp [delta,hf]
  rw [← he,objective_delta hx.symm]
  exact hx.subtour _ hn ht

omit [Fintype I] in
private theorem change_root (hx : SubtourFeasible x) (U : Finset (I × V))
    (t : V → I × V) (i : I) (T : Finset V)
    (he : ∀ a b, ¬(a = r ∧ b ∈ T) → t a = pin σ r S i a b) :
    objective (fun a b => delta U (t a) (t b)) x ≤
      objective (fun a b => delta U (pin σ r S i a b) (pin σ r S i b a)) x + ∑ a ∈ T, x r a := by
  let g (a b : V) : ℝ := if a = r ∧ b ∈ T then 1 else 0
  have hcost : objective (fun a b => g a b + g b a) x = ∑ a ∈ T, x r a := by
    have hl : (∑ a, ∑ b, g a b * x a b) = ∑ a ∈ T, x r a := by
      rw [sum_eq_single_of_mem r (mem_univ r)]
      · simp [g,ite_mul,← sum_filter]
      · intro a _ ha
        simp [g,ha]
    have hr : (∑ a, ∑ b, g b a * x a b) = ∑ a ∈ T, x r a := by
      rw [sum_comm]
      refine Eq.trans ?_ hl
      exact sum_congr rfl fun _ _ => sum_congr rfl fun a _ => by rw [hx.symm a]
    unfold objective
    simp_rw [add_mul,sum_add_distrib]
    rw [hl,hr]
    ring
  rw [← hcost,← objective_add]
  apply HalfCuts.objective_mono hx
  intro a b
  have hstep (a b) : delta U (t a) (pin σ r S i a b) ≤ g a b := by
    by_cases h : a = r ∧ b ∈ T
    · simp only [g,h,↓reduceIte,delta]
      split <;> norm_num
    · simp [he a b h,g,h,delta]
  have h₁ := delta_triangle U (t a) (pin σ r S i a b) (t b)
  have h₂ := delta_triangle U (pin σ r S i a b) (pin σ r S i b a) (t b)
  rw [delta_symm U (pin σ r S i b a) (t b)] at h₂
  linarith [hstep a b,hstep b a]

omit [Fintype I] in
/-- A change of root color costs one unit on the intervening copy. -/
theorem split_layer [Nontrivial V] (hx : SubtourFeasible x)
    (hS : ∑ a ∈ S, x r a = 1) (U : Finset (I × V)) (i : I)
    (hi : decide ((i,r) ∈ U) ≠ decide ((σ i,r) ∈ U)) :
    1 ≤ objective (fun a b => delta U (pin σ r S i a b) (pin σ r S i b a)) x := by
  obtain ⟨v,hv⟩ := exists_ne r
  by_cases h : decide ((i,r) ∈ U) ≠ decide ((i,v) ∈ U)
  · let t (a : V) := (i,a)
    have hb := mapped_cut hx U t (a := r) (b := v) h
    have hc := change_root (σ := σ) (S := S) (r := r) hx U t i S (by
      intro a b hab
      simp [pin,shift,t,hab])
    linarith
  · let t (a : V) := (if a = r then σ i else i,a)
    have ht : decide (t r ∈ U) ≠ decide (t v ∈ U) := by
      simpa [t,hv] using hi.symm.trans_eq (not_ne_iff.mp h)
    have hb := mapped_cut hx U t ht
    have hc := change_root (σ := σ) (S := S) (r := r) hx U t i Sᶜ (by
      intro a b hab
      by_cases ha : a = r
      · have h' : b ∈ S := by simpa [ha] using hab
        simp [pin,shift,t,ha,h']
      · simp [pin,shift,t,ha])
    linarith [sum_add_sum_compl S (x r),hx.row_sum r]

/-- The rotation of root edges of total weight one preserves the subtour inequalities. -/
theorem point_feasible [Nontrivial V] (hx : SubtourFeasible x)
    (hS : ∑ a ∈ S, x r a = 1)
    (hσ : ∀ f : I → Bool, (∀ i, f i = f (σ i)) → ∀ i j, f i = f j) :
    SubtourFeasible (point σ r S x) := by
  refine ⟨point_symm hx.symm,fun p => by simp [point,hx.diag_zero],
    fun p q => ite_nonneg (hx.nonneg _ _) le_rfl,point_degree hx,?_⟩
  intro U hn hu
  rw [← objective_delta (point_symm hx.symm),point_value]
  let f := fun i : I => decide ((i,r) ∈ U)
  let c := fun i a b => delta U (pin σ r S i a b) (pin σ r S i b a)
  have hnn (i : I) : 0 ≤ objective (c i) x :=
    objective_nonneg_of_entries hx fun _ _ => delta_nonneg U _ _
  by_cases hmove : ∃ i, f i ≠ f (σ i)
  · refine (RailMixture.transition_two σ f hmove).trans (sum_le_sum fun i _ => ?_)
    split
    · exact split_layer hx hS U i ‹_›
    exact hnn i
  have hstay (i : I) : f i = f (σ i) := not_ne_iff.mp fun h => hmove ⟨i,h⟩
  obtain ⟨i,a,ha⟩ : ∃ (i : I) (a : V), decide ((i,a) ∈ U) ≠ f i := by
    by_contra! h
    obtain ⟨⟨i,a⟩,ha⟩ := hn
    apply hu
    refine eq_univ_of_forall ?_
    rintro ⟨j,b⟩
    apply of_decide_eq_true
    rw [h j b, hσ f hstay j i, ← h i a]
    exact decide_eq_true ha
  have hp (a b) : decide (pin σ r S i a b ∈ U) = decide ((i,a) ∈ U) := by
    unfold pin shift
    split
    · rename_i h
      rw [h.1]
      exact (hstay i).symm
    rfl
  have hlarge : 2 ≤ objective (c i) x := by
    have he : c i = fun a b => delta U (i,a) (i,b) := by
      funext a b
      simp only [c,delta,hp]
    rw [he]
    exact mapped_cut hx U (fun v => (i,v)) (a := a) (b := r) ha
  exact hlarge.trans (single_le_sum (fun i _ => hnn i) (mem_univ i))

/-- Half the neighbors at a vertex of a uniform point have total weight one. -/
theorem half_neighbors (hx : SubtourFeasible x) (r : V) {d : ℕ} (hd : 0 < d)
    (h : ∀ a b, x a b = 0 ∨ x a b = 1 / (d : ℝ)) :
    ∃ S : Finset V, S.card = d ∧ (∀ a ∈ S, x r a = 1 / (d : ℝ)) ∧ ∑ a ∈ S, x r a = 1 := by
  let T := univ.filter fun a => x r a ≠ 0
  have ht (a) (ha : a ∈ T) : x r a = 1 / (d : ℝ) :=
    (h r a).resolve_left (mem_filter.mp ha).2
  have hs (S : Finset V) (hS : S ⊆ T) :
      ∑ a ∈ S, x r a = (S.card : ℝ) / d := by
    rw [sum_congr rfl (fun a ha => ht a (hS ha)),sum_const,nsmul_eq_mul,mul_one_div]
  have hh : ∑ a ∈ T, x r a = 2 := by
    rw [← hx.row_sum r]
    exact sum_subset (subset_univ _) (fun a _ ha => by simpa [T] using ha)
  have hn : (d : ℝ) > 0 := by exact_mod_cast hd
  rw [hs T (Subset.refl _), div_eq_iff hn.ne'] at hh
  have hcard : T.card = 2 * d := by exact_mod_cast hh
  obtain ⟨S,hS,he⟩ := exists_subset_card_eq (s := T) (n := d) (by omega)
  exact ⟨S,he,fun a ha => ht a (hS ha),by rw [hs S hS,he,div_self hn.ne']⟩

#print axioms split_layer
#print axioms point_feasible
#print axioms half_neighbors

#print axioms point_value
end
end RailBridge.Layers
