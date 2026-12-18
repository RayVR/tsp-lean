import BinaryFace
import TwinCuts

/-!
# The degree-two face of the 2-edge-connected spanning multigraph polytope

Each singleton cut has weight two or more in each spanning multigraph.
If the mean has degree two, each term of positive weight has degree two.
The cut constraints then give a tour. The proof uses the exact binary face.
-/

namespace TourHull
open Finset FractionalCuts TreeBalance TourMoments
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

private theorem delete_tip (hx : SubtourFeasible x) (hi : ∀ a b, x a b = 0 ∨ 1 ≤ x a b)
    {A : Finset V} (hA : 1 < A.card) (ht : A ≠ univ → cutWeight x A = 2) :
    ∃ v ∈ A, cutWeight x (A.erase v) = 2 := by
  by_cases hu : A = univ
  · subst A
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (univ : Finset V).card by omega)
    refine ⟨v,hv,?_⟩
    rw [← compl_singleton,cutWeight_compl hx.symm]
    exact hx.degree_two v
  have hcut := ht hu
  have hn : ∑ v ∈ A, ∑ w ∈ Aᶜ, x v w ≠ 0 := by
    change cutWeight x A ≠ 0
    rw [hcut]
    norm_num
  obtain ⟨v,hv,hvpos⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨w,hw,hwpos⟩ := exists_ne_zero_of_sum_ne_zero hvpos
  have hout : 1 ≤ ∑ w ∈ Aᶜ, x v w :=
    ((hi v w).resolve_left hwpos).trans (single_le_sum (fun i _ => hx.nonneg v i) hw)
  have hsize : (A.erase v).Nonempty := card_pos.mp (by rw [card_erase_of_mem hv]; omega)
  have hprop : A.erase v ≠ univ := fun e => (mem_erase.mp (show v ∈ A.erase v by rw [e]; exact mem_univ v)).1 rfl
  refine ⟨v,hv,le_antisymm ?_ (hx.subtour _ hsize hprop)⟩
  rw [cutWeight_erase hx.symm hx.diag_zero hv]
  have hsum := sum_add_sum_compl A (x v)
  rw [hx.row_sum] at hsum
  linarith

private theorem tight_chain (hx : SubtourFeasible x) (hi : ∀ a b, x a b = 0 ∨ 1 ≤ x a b)
    (A : Finset V) (ha : A.Nonempty) (ht : A ≠ univ → cutWeight x A = 2) :
    ∃ t : BinTree V, t.DisjointSubtrees ∧ t.leaves = A ∧ Tight t.subtrees x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h1 : A.card = 1
    · obtain ⟨v,rfl⟩ := card_eq_one.mp h1
      refine ⟨.leaf v,trivial,rfl,?_⟩
      intro B hb _ _
      simp only [BinTree.subtrees,mem_singleton] at hb
      subst B
      exact hx.degree_two v
    have h2 : 1 < A.card := by have := card_pos.mpr ha; omega
    obtain ⟨v,hv,he⟩ := delete_tip hx hi h2 ht
    have hpos : (A.erase v).Nonempty := card_pos.mp (by rw [card_erase_of_mem hv]; omega)
    obtain ⟨t,hd,hl,hs⟩ := ih _ (erase_ssubset hv) hpos (fun _ => he)
    have heq : (BinTree.leaf v).leaves ∪ t.leaves = A := by
      rw [BinTree.leaves,hl]
      ext w
      by_cases hw : w = v <;> simp [hw,hv]
    refine ⟨.node (.leaf v) t,⟨?_,trivial,hd⟩,heq,?_⟩
    · simp [BinTree.leaves,hl]
    intro B hb hn hp
    rw [BinTree.subtrees,heq,mem_insert,mem_union,BinTree.subtrees,mem_singleton] at hb
    rcases hb with rfl | rfl | hb
    · exact ht hp
    · exact hx.degree_two v
    · exact hs B hb hn hp

/-- Each subtour point with minimum positive entry one belongs to the tour hull. -/
theorem unit_support (hn : 3 ≤ Fintype.card V) (r : V)
    (hx : SubtourFeasible x) (hi : ∀ a b, x a b = 0 ∨ 1 ≤ x a b) :
    x ∈ convexHull ℝ (points r) := by
  have h01 (a b : V) : x a b = 0 ∨ x a b = 1 := by
    rcases hi a b with h|h
    · exact Or.inl h
    right
    by_cases hab : a = b
    · subst b
      linarith [hx.diag_zero a]
    have hp : ({a,b} : Finset V) ≠ univ := by
      intro e
      have := congrArg Finset.card e
      rw [card_pair hab,card_univ] at this
      omega
    have hc := hx.subtour {a,b} (by simp) hp
    rw [cut_pair hx hab] at hc
    linarith
  obtain ⟨t,hd,hl,hs⟩ := tight_chain hx hi univ ⟨r,mem_univ _⟩ (fun h => (h rfl).elim)
  have ht : Tight t.sides x := by
    intro A ha hne hp
    rcases mem_union.mp ha with h|h
    · exact hs A h hne hp
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    rw [cutWeight_compl hx.symm]
    apply hs B hb
    · by_contra he
      simp [not_nonempty_iff_eq_empty.mp he] at hp
    · rintro rfl
      simp at hne
  have hbox (u v : V) : x u v ≤ 1 := by rcases h01 u v with he|he <;> simp [he]
  apply convexHull_mono (𝕜 := ℝ) (show {z ∈ points r | Tight t.sides z} ⊆ points r from
    fun _ hz => hz.1)
  rw [← BinaryFace.exact_projection hn r t hd hl (le_refl 2)]
  refine ⟨ht,moment x,signed (feasible_of_box hx hbox) h01 2,?_⟩
  funext u v
  simpa only [moment_empty,insert_empty_eq,one_mul] using (moment_insert_one h01 ∅ u v).symm

/-- The edge multiplicities of 2-edge-connected spanning multigraphs without loops. -/
def spanning (V : Type) [Fintype V] [DecidableEq V] : Set (V → V → ℝ) :=
  {z | (∀ i j, z i j = z j i) ∧ (∀ i, z i i = 0) ∧
    (∀ i j, ∃ k : ℕ, z i j = k) ∧
    ∀ A : Finset V, A.Nonempty → A ≠ univ → 2 ≤ cutWeight z A}

private theorem spanning_degree (hn : 3 ≤ Fintype.card V) (r : V)
    (hx : x ∈ convexHull ℝ (spanning V)) :
    (∀ v, 2 ≤ ∑ w, x v w) ∧ ((∀ v, ∑ w, x v w = 2) → x ∈ convexHull ℝ (points r)) := by
  let K : Set (V → V → ℝ) := {z | (∀ v, 2 ≤ ∑ w, z v w) ∧
    ((∀ v, ∑ w, z v w = 2) → z ∈ convexHull ℝ (points r))}
  have hsub : spanning V ⊆ K := by
    rintro z ⟨hs,hd,hi,hc⟩
    have hrow (v : V) : degree z v = ∑ w, z v w := by
      rw [degree,cutWeight,crossWeight,sum_singleton,compl_singleton,
        ← add_sum_erase univ (z v) (mem_univ v),hd,zero_add]
    constructor
    · intro v
      rw [← hrow]
      apply hc _ (singleton_nonempty v)
      intro he
      have := congrArg Finset.card he
      rw [card_singleton,card_univ] at this
      omega
    intro he
    apply unit_support hn r
    · refine ⟨hs,hd,?_,fun v => (hrow v).trans (he v),hc⟩
      intro i j
      obtain ⟨k,hk⟩ := hi i j
      rw [hk]
      positivity
    · intro i j
      obtain ⟨k,hk⟩ := hi i j
      rw [hk]
      exact_mod_cast (show k = 0 ∨ 1 ≤ k by omega)
  have hconv : Convex ℝ K := by
    rw [convex_iff_forall_pos]
    intro y hy z hz a b ha hb hab
    have hsum (v : V) : ∑ w, (a • y + b • z) v w =
        a * ∑ w, y v w + b * ∑ w, z v w := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,mul_sum]
    have hy0 (v : V) := mul_nonneg ha.le (sub_nonneg.mpr (hy.1 v))
    have hz0 (v : V) := mul_nonneg hb.le (sub_nonneg.mpr (hz.1 v))
    constructor
    · intro v
      rw [hsum]
      linarith only [hy0 v,hz0 v,hab]
    intro he
    have ht (v : V) : ∑ w, y v w = 2 ∧ ∑ w, z v w = 2 := by
      have h1 := he v
      rw [hsum] at h1
      have h2 : a * ((∑ w, y v w) - 2) = 0 := by linarith only [h1,hy0 v,hz0 v,hab]
      have h3 : b * ((∑ w, z v w) - 2) = 0 := by linarith only [h1,hy0 v,hz0 v,hab]
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha.ne'),
        sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hb.ne')⟩
    exact convex_convexHull ℝ _ (hy.2 fun v => (ht v).1) (hz.2 fun v => (ht v).2)
      ha.le hb.le hab
  exact convexHull_min hsub hconv hx

/-- On the degree-two face, domination of a spanning mixture is equivalent to tour hull membership. -/
theorem spanning_iff (hn : 3 ≤ Fintype.card V) (r : V) (hx : ∀ v, ∑ w, x v w = 2) :
    (∃ z ∈ convexHull ℝ (spanning V), z ≤ x) ↔ x ∈ convexHull ℝ (points r) := by
  constructor
  · rintro ⟨z,hz,hle⟩
    obtain ⟨hlo,hmem⟩ := spanning_degree hn r hz
    have hrow (v : V) : ∑ w, z v w = ∑ w, x v w :=
      le_antisymm (sum_le_sum fun w _ => hle v w) ((hx v).le.trans (hlo v))
    have he : z = x := by
      funext v w
      exact (sum_eq_sum_iff_of_le (fun u _ => hle v u)).mp (hrow v) w (mem_univ w)
    rw [← he]
    exact hmem fun v => (hrow v).trans (hx v)
  intro hm
  refine ⟨x,convexHull_mono ?_ hm,le_rfl⟩
  rintro z ⟨hz,h01,_⟩
  refine ⟨hz.symm,hz.diag_zero,?_,hz.subtour⟩
  intro i j
  rcases h01 i j with h|h
  · exact ⟨0,by simpa using h⟩
  · exact ⟨1,by simpa using h⟩

#print axioms spanning_iff
#print axioms unit_support
end
end TourHull
