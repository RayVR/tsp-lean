import ManyPairs.CutWeight
import ManyPairs.RateCuts

/-!
# Cuts after a choice of links between cubic graphs

At a vertex of a cubic component, a change of side rules out one remaining cut edge.
For a cut between components, the selected links must supply two edges.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {C A : Finset E}

omit [Fintype V] in
/-- No cut of a cubic graph with no cuts of size one or two
has just one edge outside a specified star. -/
theorem cubic_off_star (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f : V → Bool, (∀ e ∈ C, f (g e).1 = f (g e).2) ∨
      3 ≤ ∑ e ∈ C, jump (f (g e).1) (f (g e).2))
    (v : V) (hd : (star g v ∩ C).card = 3) (f : V → Bool) :
    (∑ e ∈ C \ star g v, jump (f (g e).1) (f (g e).2)) ≠ 1 := by
  let y (e : E) : ℝ := if e ∈ C then 1 else 0
  have hcross (p : V → Bool) (S : Finset E) :
      (∑ e ∈ S, if p (g e).1 ≠ p (g e).2 then y e else 0) =
      ((∑ e ∈ S ∩ C, jump (p (g e).1) (p (g e).2) : ℕ) : ℝ) := by
    rw [← filter_mem_eq_inter,Nat.cast_sum,sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ C <;> by_cases hp : p (g e).1 = p (g e).2 <;> simp [h,hp,y,jump]
  have heq (p : V → Bool) : RailFold.cross g y p =
      ((∑ e ∈ C, jump (p (g e).1) (p (g e).2) : ℕ) : ℝ) := by
    simpa only [univ_inter] using hcross p univ
  let t := fun i => f i ^^ decide (i = v)
  intro h1
  have hp (p : V → Bool)
      (ho : ∀ e ∈ C \ star g v, p (g e).1 = f (g e).1 ∧ p (g e).2 = f (g e).2) :
      3 ≤ RailFold.cross g y p := by
    rw [heq]
    rcases hc p with h|h
    · have hz : (∑ e ∈ C \ star g v, jump (f (g e).1) (f (g e).2)) = 0 := by
        apply sum_eq_zero
        intro e he
        rw [← (ho e he).1,← (ho e he).2,h e (mem_sdiff.mp he).1]
        simp [jump]
      omega
    exact_mod_cast h
  have hpt : 3 ≤ RailFold.cross g y t := by
    apply hp t
    intro e he
    have hn := (mem_sdiff.mp he).2
    rw [CycleMidpoint.star_iff hl,not_or] at hn
    simp [t,hn.1,hn.2]
  have hf := hp f fun _ _ => ⟨rfl,rfl⟩
  have hstar : (∑ e ∈ star g v, y e) = 3 := by
    unfold y
    rw [← sum_filter,filter_mem_eq_inter,sum_const,hd]
    norm_num
  have h := cross_vertex_flip (g := g) (y := y) f v
  rw [hstar,hcross,show (univ \ star g v) ∩ C = C \ star g v by ext; simp [and_comm],h1] at h
  change RailFold.cross g y f + RailFold.cross g y t = _ at h
  push_cast at h
  linarith
#print axioms cubic_off_star

omit [Fintype V] in
private theorem retained_three_not_in_star
    (hdeg : ∀ v, (star g v).card ≤ 4)
    (hmin : ∀ f, PathSubtour.Nonconstant f →
      2 ≤ (A.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (f : V → Bool) (v : V)
    (hn : ∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y)
    (hs : (A.filter fun e => f (g e).1 ≠ f (g e).2).card = 3) :
    ¬ A.filter (fun e => f (g e).1 ≠ f (g e).2) ⊆ star g v := by
  intro hsub
  let t := fun x => f x ^^ decide (x = v)
  have ht : PathSubtour.Nonconstant t := by
    obtain ⟨x, y, hx, hy, hxy⟩ := hn
    exact ⟨x, y, by simpa [t, hx, hy] using hxy⟩
  let w : E → ℝ := fun e => if e ∈ A then 1 else 0
  have hcross (p : V → Bool) :
      RailFold.cross g w p =
        ((A.filter fun e => p (g e).1 ≠ p (g e).2).card : ℝ) := by
    unfold RailFold.cross w
    rw [← sum_filter]
    rw [sum_ite, sum_const_zero, add_zero]
    rw [show (univ.filter fun e => p (g e).1 ≠ p (g e).2).filter (fun e => e ∈ A) =
      A.filter (fun e => p (g e).1 ≠ p (g e).2) by ext; simp [and_comm]]
    simp
  have hoff :
      (∑ e ∈ univ \ star g v,
        if f (g e).1 ≠ f (g e).2 then w e else 0) = 0 := by
    apply sum_eq_zero
    intro e he
    split
    · next hcrossing =>
        have heA : e ∉ A := by
          intro heA
          exact (mem_sdiff.mp he).2 (hsub (mem_filter.mpr ⟨heA, hcrossing⟩))
        simp [w, heA]
    · rfl
  have hstar : (∑ e ∈ star g v, w e) ≤ 4 := by
    calc
      (∑ e ∈ star g v, w e) = ((star g v ∩ A).card : ℝ) := by
        unfold w
        rw [sum_ite, sum_const_zero, add_zero, filter_mem_eq_inter, sum_const,
          nsmul_eq_mul, mul_one]
      _ ≤ 4 := by
        exact_mod_cast (card_le_card inter_subset_left).trans (hdeg v)
  have hflip := cross_vertex_flip (g := g) (y := w) f v
  rw [hcross f, hcross t, hoff, hs] at hflip
  have htmin : (2 : ℝ) ≤ (A.filter fun e => t (g e).1 ≠ t (g e).2).card := by
    exact_mod_cast hmin t ht
  norm_num at hflip
  linarith

omit [Fintype V] in
/-- Each two-edge cut uses only links. If two edges of a proper three-edge cut meet,
the third edge is a link. -/
theorem retained_cuts
    (hCA : C ⊆ A) (hdeg : ∀ v, (star g v).card ≤ 4)
    (hc : ∀ f : V → Bool, (∀ e ∈ C, f (g e).1 = f (g e).2) ∨
      3 ≤ ∑ e ∈ C, jump (f (g e).1) (f (g e).2))
    (hv : ∀ (v : V) (f : V → Bool),
      (∑ e ∈ C \ star g v, jump (f (g e).1) (f (g e).2)) ≠ 1)
    (hA : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ C, f (g e).1 = f (g e).2) →
        2 ≤ ∑ e ∈ A, jump (f (g e).1) (f (g e).2)) :
    (∀ f : V → Bool, PathSubtour.Nonconstant f →
      2 ≤ (A.filter fun e => f (g e).1 ≠ f (g e).2).card) ∧
    (∀ f : V → Bool, (A.filter fun e => f (g e).1 ≠ f (g e).2).card = 2 →
      ∀ e ∈ A, f (g e).1 ≠ f (g e).2 → e ∉ C) ∧
    ∀ (f : V → Bool) v (M : Finset E), M ⊆ star g v → M ⊆ A → M.card = 2 →
      ∀ e ∈ A, e ∉ M →
      (A.filter fun d => f (g d).1 ≠ f (g d).2) = insert e M →
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) → e ∉ C := by
  have hmin (f : V → Bool) (hn : PathSubtour.Nonconstant f) :
      2 ≤ (A.filter fun e => f (g e).1 ≠ f (g e).2).card := by
    rcases hc f with h | h
    · simpa only [card_filter, jump, ne_eq, ite_not] using hA f hn h
    have hle := h.trans (sum_le_sum_of_subset_of_nonneg hCA
      (f := fun e => jump (f (g e).1) (f (g e).2)) fun _ _ _ => Nat.zero_le _)
    have hle' : 3 ≤ (A.filter fun e => f (g e).1 ≠ f (g e).2).card := by
      simpa only [card_filter, jump, ne_eq, ite_not] using hle
    omega
  refine ⟨hmin, ?_, ?_⟩
  · intro f hcard e heA hecross heC
    rcases hc f with h | h
    · exact hecross (h e heC)
    have hle := h.trans (sum_le_sum_of_subset_of_nonneg hCA
      (f := fun e => jump (f (g e).1) (f (g e).2)) fun _ _ _ => Nat.zero_le _)
    have hle' : 3 ≤ (A.filter fun e => f (g e).1 ≠ f (g e).2).card := by
      simpa only [card_filter, jump, ne_eq, ite_not] using hle
    omega
  intro f v M hm hmA hM e heA heM heq hn heC
  have hoff : e ∉ star g v := by
    intro hes
    apply retained_three_not_in_star hdeg hmin f v hn
      (by rw [heq, card_insert_of_not_mem heM, hM])
    rw [heq]
    exact insert_subset hes hm
  apply hv v f
  rw [sum_eq_single_of_mem e (mem_sdiff.mpr ⟨heC, hoff⟩)]
  · have hecut : e ∈ A.filter fun d => f (g d).1 ≠ f (g d).2 := by
      rw [heq]
      exact mem_insert_self _ _
    exact if_neg (mem_filter.mp hecut).2
  · intro d hd hde
    refine if_pos ?_
    by_contra hflat
    have hdA : d ∈ A := hCA (mem_sdiff.mp hd).1
    have hdcut : d ∈ A.filter fun x => f (g x).1 ≠ f (g x).2 :=
      mem_filter.mpr ⟨hdA, hflat⟩
    rw [heq] at hdcut
    have hdM := (mem_insert.mp hdcut).resolve_left hde
    exact (mem_sdiff.mp hd).2 (hm hdM)

#print axioms retained_cuts

end
end RailBridge.Paired
