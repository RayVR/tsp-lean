import GirthTours.Rows
import QuarticWalkCost

/-!
# Small components with a specified short cycle cover

Each small component contains an edge of the cover.
Each endpoint has many paid edges. Count all such endpoints
in all factors with the same set of paid edges.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

variable {R P X : Finset E} {b m t : ℕ}

theorem paid_vertices (hl : ∀ e, (g e).1 ≠ (g e).2) (P : Finset E) (d : ℕ) :
    d * (univ.filter fun v => d ≤ (P ∩ border g {v}).card).card ≤ 2 * P.card := by
  let U := (univ.filter fun v => d ≤ (P ∩ border g {v}).card)
  have h (v : V) : border g {v} = Paired.star g v := by
    ext e
    by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v <;> simp [Paired.star,h₁,h₂]
  calc
    d * U.card = ∑ _ ∈ U, d := by simp [mul_comm]
    _ ≤ ∑ v ∈ U, (P ∩ border g {v}).card := sum_le_sum fun _ hv => (mem_filter.mp hv).2
    _ ≤ ∑ v, (P ∩ border g {v}).card := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ e ∈ P, (1 + 1 : ℕ) := by
      simp_rw [h,← filter_mem_eq_inter,card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun e _ => (Paired.edge_sum_of_star hl (fun _ => (1:ℕ)) e).symm
    _ = _ := by simp [mul_comm]

theorem summed_endpoints {Y : Fin d → Finset E} (hu : ∀ e, ∃! i, e ∈ Y i)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : ∀ v, (R ∩ border g {v}).card ≤ b) (P : Finset E) :
    d * (∑ i, ∑ v ∈ (univ.filter fun v => d ≤ (P ∩ border g {v}).card), (Y i ∩ (R ∩ border g {v})).card)
    ≤ b * (2 * P.card) := by
  rw [sum_comm]
  have h (v : V) : (∑ i, (Y i ∩ (R ∩ border g {v})).card) ≤ b := by
    rw [← copies_sum]
    have he (e) : copies Y e = 1 := covered hu e
    simpa only [he,sum_const,smul_eq_mul,mul_one] using hb v
  have hs := sum_le_sum (s := (univ.filter fun v => d ≤ (P ∩ border g {v}).card)) fun v _ => h v
  apply (Nat.mul_le_mul_left d hs).trans
  rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm _ b]
  exact Nat.mul_le_mul_left _ (paid_vertices hl P d)

theorem small_paid
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hb : ∀ v, (R ∩ border g {v}).card ≤ b)
    (hg : Girth (fun e : {e // e ∉ R} => g e) m) (hmd : m + b ≤ d+2)
    (ha : A.Nonempty) (hs : A.card < m) (hp : border g A ⊆ P) (v) (hv : v ∈ A) :
    d ≤ (P ∩ border g {v}).card := by
  let f (e : {e // e ∉ R}) := g e
  have hi : (inside f A ∩ border f {v}).card < A.card :=
    (card_le_card inter_subset_left).trans_lt (hg A ha hs)
  have hh : (inside g A ∩ border g {v}).card ≤ (inside f A ∩ border f {v}).card + b :=
    lost_degree hb A v
  have hsub : border g {v} ⊆ (inside g A ∩ border g {v}) ∪ (P ∩ border g {v}) := by
    intro e he
    by_cases hi' : e ∈ inside g A
    · exact mem_union_left _ (mem_inter.mpr ⟨hi',he⟩)
    refine mem_union_right _ (mem_inter.mpr ⟨hp (mem_border.mpr ?_),he⟩)
    intro h
    apply hi'
    by_cases h' : (g e).1 = v
    · have h₁ : (g e).1 ∈ A := h' ▸ hv
      exact mem_inside.mpr ⟨h₁,h.mp h₁⟩
    have h₂ : (g e).2 = v := by simpa [h'] using he
    have hu : (g e).2 ∈ A := h₂ ▸ hv
    exact mem_inside.mpr ⟨h.mpr hu,hu⟩
  have hw := (card_le_card hsub).trans (card_union_le _ _)
  have ht := volume hd {v}
  have hz : inside g {v} = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inside.mp he
    exact hl e ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm)
  rw [hz,card_empty,card_singleton,mul_one] at ht
  omega

#print axioms paid_vertices
#print axioms summed_endpoints
#print axioms small_paid

theorem small_charge
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hb : ∀ v, (R ∩ border g {v}).card ≤ b)
    (hg : Girth (fun e : {e // e ∉ R} => g e) m) (hmd : m + b ≤ d+2)
    (ha : A.Nonempty) (hs : A.card < m) (hp : border g A ⊆ P)
    (hX : Two g X) (hc : Closed g X A) :
    2 ≤ ∑ v ∈ A, (if d ≤ (P ∩ border g {v}).card then (X ∩ (R ∩ border g {v})).card else 0) := by
  have he : ∃ e ∈ X ∩ inside g A, e ∈ R := by
    by_contra! h
    have hsub : X ∩ inside g A ⊆ inside g A \ R := fun e he =>
      mem_sdiff.mpr ⟨(mem_inter.mp he).2,h e he⟩
    have ht := hg A ha hs
    rw [clean_inside] at ht
    have := card_le_card hsub
    rw [hX.closed_edges hc] at this
    omega
  obtain ⟨e,he,heR⟩ := he
  obtain ⟨heX,heA⟩ := mem_inter.mp he
  obtain ⟨h₁,h₂⟩ := mem_inside.mp heA
  have hs' : {(g e).1,(g e).2} ⊆ A := insert_subset h₁ (singleton_subset_iff.mpr h₂)
  have hinc (v) (hv : v ∈ ({(g e).1,(g e).2} : Finset V)) :
      1 ≤ (if d ≤ (P ∩ border g {v}).card then (X ∩ (R ∩ border g {v})).card else 0) := by
    rw [if_pos (small_paid hl hd hb hg hmd ha hs hp v (hs' hv))]
    refine card_pos.mpr ⟨e,mem_inter.mpr ⟨heX,mem_inter.mpr ⟨heR,?_⟩⟩⟩
    rcases mem_insert.mp hv with rfl|h
    · simp [(hl e).symm]
    rw [mem_singleton.mp h]
    simp [hl e]
  have h := sum_le_sum hinc
  rw [sum_const,smul_eq_mul,mul_one,card_pair (hl e)] at h
  exact h.trans (sum_le_sum_of_subset hs')

#print axioms small_charge

end
end RailBridge.GirthTours
