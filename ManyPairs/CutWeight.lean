import ManyPairs.Subquartic
import RailFold.Cuts
import CycleTours

/-!
# Weight estimates for small cuts
-/

namespace RailBridge.Paired
open Finset FractionalCuts TSPRealTours RailFold
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {y : E → ℝ}

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem cross_count (hy : ∀ e, y e ≤ 1)
    (f : V → Bool) (g : E → V × V) :
    cross g y f ≤ (boundary g f : ℝ) := by
  unfold cross boundary
  rw [Nat.cast_sum]
  refine sum_le_sum fun e _ => ?_
  by_cases he : f (g e).1 = f (g e).2 <;> simp [he,jump,hy e]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem support_mincut (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ cross g y f)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) : 2 ≤ boundary g f := by
  have := (hc f hf).trans (cross_count (fun e => (hy e).2) f g)
  exact_mod_cast this

#print axioms support_mincut

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem unit_on_two (hc : ∀ f, PathSubtour.Nonconstant f → 2 ≤ cross g y f)
    (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (f : V → Bool) (hf : boundary g f = 2)
    (e : E) (he : f (g e).1 ≠ f (g e).2) : y e = 1 := by
  refine le_antisymm (hy e).2 ?_
  by_contra! hn
  have hb := hc f ⟨_,_,he⟩
  have hlt : cross g y f < (boundary g f : ℝ) := by
    unfold cross boundary
    rw [Nat.cast_sum]
    refine sum_lt_sum (fun d _ => ?_) ⟨e,mem_univ _,?_⟩
    · by_cases h : f (g d).1 = f (g d).2 <;> simp [h,jump,(hy d).2]
    simp [jump,he,hn]
  rw [hf] at hlt
  norm_num at hlt
  linarith

#print axioms unit_on_two

private theorem xor_price (a b c d : Bool) (r : ℝ) :
    (if a ≠ b then r else 0) + (if (a ^^ c) ≠ (b ^^ d) then r else 0) =
    (if c ≠ d then r else 0) +
      2 * (if ¬ c ≠ d then (if a ≠ b then r else 0) else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num <;> ring

omit [Fintype V] in
/-- A vertex flip separates its star contribution from all other cut edges. -/
theorem cross_vertex_flip (f : V → Bool) (v : V) :
    cross g y f + cross g y (fun i => f i ^^ decide (i = v)) =
      (∑ e ∈ star g v, y e) +
        2 * ∑ e ∈ univ \ star g v, if f (g e).1 ≠ f (g e).2 then y e else 0 := by
  let s (i : V) := decide (i = v)
  let t (i : V) := f i ^^ s i
  have hs : cross g y s = ∑ e ∈ star g v, y e := by
    unfold cross star
    rw [sum_filter]
  have hid : cross g y f + cross g y t = cross g y s +
      2 * ∑ e ∈ univ \ star g v, if f (g e).1 ≠ f (g e).2 then y e else 0 := by
    rw [sdiff_eq_filter, sum_filter, mul_sum]
    unfold cross
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [star, mem_filter, mem_univ, true_and]
    exact xor_price (f (g e).1) (f (g e).2) (s (g e).1) (s (g e).2) (y e)
  simpa only [t, s, hs] using hid

omit [Fintype V] [DecidableEq V] in
/-- Two cuts with the same pair force a unit third edge unless their third edges are equal. -/
theorem same_pair_thirds (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2 ≤ cross g y f)
    (M : Finset E) {e d : E} (he : e ∉ M) (hd : d ∉ M)
    (f h : V → Bool)
    (hf : (univ.filter fun a => f (g a).1 ≠ f (g a).2) = insert e M)
    (hh : (univ.filter fun a => h (g a).1 ≠ h (g a).2) = insert d M) :
    e = d ∨ y e = 1 := by
  by_cases hed : e = d
  · exact Or.inl hed
  right
  let t (v : V) := f v ^^ h v
  have hxor (a b c d : Bool) :
      (Bool.xor a c ≠ Bool.xor b d) ↔ (a ≠ b) ≠ (c ≠ d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have ht : (univ.filter fun a => t (g a).1 ≠ t (g a).2) = {e,d} := by
    ext a
    have hfa : (f (g a).1 ≠ f (g a).2) ↔ a = e ∨ a ∈ M := by
      simpa using congrArg (fun S : Finset E => a ∈ S) hf
    have hha : (h (g a).1 ≠ h (g a).2) ↔ a = d ∨ a ∈ M := by
      simpa using congrArg (fun S : Finset E => a ∈ S) hh
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, t, hxor, hfa, hha]
    by_cases hae : a = e <;> by_cases had : a = d <;> by_cases haM : a ∈ M <;>
      simp_all
  have het : t (g e).1 ≠ t (g e).2 := by
    have hem : e ∈ univ.filter fun a => t (g a).1 ≠ t (g a).2 := by
      rw [ht]
      simp
    exact (mem_filter.mp hem).2
  have hcross : cross g y t = y e + y d := by
    unfold cross
    rw [← sum_filter, ht]
    simp [hed]
  have hbound := hc t ⟨(g e).1, (g e).2, het⟩
  rw [hcross] at hbound
  exact le_antisymm (hy e).2 (by linarith [(hy d).2])

omit [Fintype V] in
/-- A three-edge cut gives a deficit bound at the vertex that contains its fixed pair. -/
theorem three_cut_star_deficit (hy : ∀ e, 0 < y e ∧ y e ≤ 1)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2 ≤ cross g y f)
    (f : V → Bool) (v : V) (M : Finset E)
    (hm : M ⊆ star g v) (e : E)
    (hf : (univ.filter fun a => f (g a).1 ≠ f (g a).2) = insert e M)
    (h : ∃ x z, x ≠ v ∧ z ≠ v ∧ f x ≠ f z) :
    2 * (1 - y e) ≤ (∑ a ∈ star g v, y a) - 2 := by
  obtain ⟨x,z,hxv,hzv,hxz⟩ := h
  let t (i : V) := f i ^^ decide (i = v)
  have hflip := cross_vertex_flip (g := g) (y := y) f v
  have hfbound := hc f ⟨x,z,hxz⟩
  have htbound := hc t ⟨x,z,by simpa [t, hxv, hzv] using hxz⟩
  have haway :
      (∑ d ∈ univ \ star g v, if f (g d).1 ≠ f (g d).2 then y d else 0) ≤ y e := by
    rw [← sum_filter]
    have hs : ((univ \ star g v).filter fun d => f (g d).1 ≠ f (g d).2) ⊆ {e} := by
      intro d hd'
      have hcut : d ∈ insert e M := hf ▸ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd').2⟩
      exact mem_singleton.mpr ((mem_insert.mp hcut).resolve_right fun hdm =>
        (mem_sdiff.mp (mem_filter.mp hd').1).2 (hm hdm))
    exact (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => (hy d).1.le)).trans_eq
      (sum_singleton y e)
  dsimp only [t] at htbound hflip
  linarith

#print axioms cross_vertex_flip
#print axioms same_pair_thirds
#print axioms three_cut_star_deficit

/-- If every vertex has degree two, all edges form a connected even walk. -/
theorem degree_two_cost [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hmin : ∀ f, PathSubtour.Nonconstant f → 2 ≤ boundary g f)
    (hex : ¬ ∃ v, 3 ≤ (star g v).card)
    (w : E → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*a ≤
        4 * Fintype.card V * a + ∑ e, max (w e - a) (4 * (w e - a)) := by
  have hdeg (v : V) : (star g v).card = 2 := by
    have := star_lower hmin v
    have hlt : ¬ 3 ≤ (star g v).card := fun h => hex ⟨v,h⟩
    omega
  have he : EvenState g univ := even_of_degree_two (by simp [hdeg])
  have hfull : Connected g univ := by
    intro f hf v u
    by_contra hne
    have hcut := hmin f ⟨v,u,hne⟩
    have hz : boundary g f = 0 := sum_eq_zero fun e he => by simp [jump,hf e he]
    omega
  refine ⟨univ,∅,he,by simpa using hfull,?_⟩
  have hcard : Fintype.card E = Fintype.card V := by
    have hi := incidence_total hl
    simp [hdeg,mul_comm] at hi
    omega
  have hstep := sum_le_sum (s := univ) (fun e _ =>
    show 3 * (w e - a) ≤ max (w e - a) (4 * (w e - a)) by
      rcases le_total (w e) a with h|h
      · exact le_max_of_le_left (by linarith)
      exact le_max_of_le_right (by linarith))
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,hcard,nsmul_eq_mul] at hstep
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 2 ≤ Fintype.card V from Fintype.one_lt_card)
  rw [sum_empty]
  linarith only [hstep,mul_le_mul_of_nonneg_right hn ha]

#print axioms degree_two_cost

end
end RailBridge.Paired
