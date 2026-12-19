import SquareHalves
import SquareTriangles

/-!
# Extreme points with disjoint fractional squares

A point is extreme if and only if each square has two distinct partners.
A point with m squares is the mean of a list of 2^m extreme square points.
All members have the same values as the initial point on each fixed edge.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {x : V → V → ℝ}

theorem Point.extreme_iff (hn : 3 ≤ Fintype.card V) (h : Point v x) :
    x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ↔ TwoPartners v x := by
  classical
  refine ⟨fun hx => ?_,fun ht => h.extreme_of_triangles hn (h.triangles ht)⟩
  by_contra ht
  obtain ⟨J,_,w,y,z,_,hy,hz,he,hyx,_⟩ := h.halve ht
  have hs : x ∈ openSegment ℝ y z :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,he⟩
  exact hyx (hx.2 (show y ∈ {p | SubtourFeasible p} from hy.feasible)
    (show z ∈ {p | SubtourFeasible p} from hz.feasible) hs).1

/-- All fractional edges are squares. Each square has two distinct partners. -/
def Paired (x : V → V → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (w : J × Bool × Bool → V), Point w x ∧ TwoPartners w x

variable (hn : 3 ≤ Fintype.card V)

include hn in
theorem Paired.extreme (hp : Paired x) :
    x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} := by
  obtain ⟨J,_,w,h,ht⟩ := hp
  exact (h.extreme_iff hn).mpr ht

private theorem join_lists {y z : V → V → ℝ} {n : ℕ}
    (h : (1/2 : ℝ) • y + (1/2 : ℝ) • z = x)
    (hw : ∀ a b, x a b ≠ 1 / 2 → y a b = x a b ∧ z a b = x a b)
    (Y Z : Fin n → V → V → ℝ) (hy : ∀ j, Paired (Y j)) (hz : ∀ j, Paired (Z j))
    (hY : ∀ a b, (∑ j, Y j a b) = (n : ℝ) * y a b)
    (hZ : ∀ a b, (∑ j, Z j a b) = (n : ℝ) * z a b)
    (hfy : ∀ j a b, y a b ≠ 1 / 2 → Y j a b = y a b)
    (hfz : ∀ j a b, z a b ≠ 1 / 2 → Z j a b = z a b) :
    ∃ M : Fin (n + n) → V → V → ℝ, (∀ j, Paired (M j)) ∧
      (∀ a b, (∑ j, M j a b) = ((n + n : ℕ) : ℝ) * x a b) ∧
      ∀ j a b, x a b ≠ 1 / 2 → M j a b = x a b := by
  let M : Fin (n+n) → V → V → ℝ := Fin.addCases Y Z
  refine ⟨M,?_,?_,?_⟩
  · intro j
    cases j using Fin.addCases
    · simp only [M, Fin.addCases_left]; exact hy _
    · simp only [M, Fin.addCases_right]; exact hz _
  · intro a b
    have he := congrFun (congrFun h a) b
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
    rw [Fin.sum_univ_add]
    simp only [M,Fin.addCases_left,Fin.addCases_right,hY,hZ,Nat.cast_add,← he]
    ring
  · intro j a b hab
    obtain ⟨hey,hez⟩ := hw a b hab
    cases j using Fin.addCases
    · simp only [M,Fin.addCases_left,hfy _ a b (hey ▸ hab : y a b ≠ 1 / 2),hey]
    · simp only [M,Fin.addCases_right,hfz _ a b (hez ▸ hab : z a b ≠ 1 / 2),hez]

private theorem list_bound (n : ℕ) (h : Point v x) (hn : Fintype.card I ≤ n) :
    ∃ M : Fin (2 ^ n) → V → V → ℝ, (∀ j, Paired (M j)) ∧
      (∀ a b, (∑ j, M j a b) = ((2 ^ n : ℕ) : ℝ) * x a b) ∧
      ∀ j a b, x a b ≠ 1 / 2 → M j a b = x a b := by
  classical
  induction n generalizing I x with
  | zero =>
    have hem : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    have ht : TwoPartners v x := fun i => (hem.false i).elim
    exact ⟨fun _ => x,fun _ => ⟨I,inferInstance,v,h,ht⟩,by simp,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    by_cases ht : TwoPartners v x
    · exact ⟨fun _ => x,fun _ => ⟨I,inferInstance,v,h,ht⟩,by simp [nsmul_eq_mul],fun _ _ _ _ => rfl⟩
    obtain ⟨J,_,w,y,z,hj,hy,hz,he,_,hw⟩ := h.halve ht
    have hjn : Fintype.card J ≤ n := by omega
    obtain ⟨Y,hY,hs,hf⟩ := ih hy hjn
    obtain ⟨Z,hZ,ht,hg⟩ := ih hz hjn
    rw [pow_succ, Nat.mul_two]
    exact join_lists he hw Y Z hY hZ hs ht hf hg

theorem Point.dyadic (h : Point v x) :
    ∃ M : Fin (2 ^ Fintype.card I) → V → V → ℝ, (∀ j, Paired (M j)) ∧
      (∀ a b, (∑ j, M j a b) = (2 : ℝ) ^ Fintype.card I * x a b) ∧
      ∀ j a b, x a b ≠ 1 / 2 → M j a b = x a b := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using list_bound (Fintype.card I) h le_rfl

#print axioms Point.extreme_iff
#print axioms Point.dyadic

theorem Point.cheaper_paired (h : Point v x) (c : V → V → ℝ) :
    ∃ y : V → V → ℝ, Paired y ∧ objective c y ≤ objective c x ∧
      ∀ u w, x u w ≠ 1 / 2 → y u w = x u w := by
  obtain ⟨M,hp,he,hf⟩ := h.dyadic
  have ho : (∑ j, objective c (M j)) = ∑ _j : Fin (2 ^ Fintype.card I), objective c x := by
    calc
      (∑ j, objective c (M j)) = objective (fun u w => ∑ j, M j u w) c := by
        rw [CutObjectives.objective_sum]
        exact sum_congr rfl fun j _ => CutObjectives.objective_comm _ _
      _ = (2 : ℝ) ^ Fintype.card I * objective c x := by
        simp_rw [he]
        rw [CutObjectives.objective_mul,CutObjectives.objective_comm]
      _ = _ := by simp [nsmul_eq_mul]
  by_contra! hn
  have hp' := pow_pos (by decide : 0 < (2 : ℕ)) (Fintype.card I)
  have hu : (univ : Finset (Fin (2 ^ Fintype.card I))).Nonempty := ⟨⟨0,hp'⟩,mem_univ _⟩
  have hl : (∑ _j : Fin (2 ^ Fintype.card I), objective c x) <
      ∑ j, objective c (M j) := by
    refine sum_lt_sum_of_nonempty hu fun j _ => ?_
    by_contra! hj
    obtain ⟨u,w,hw,hne⟩ := hn (M j) (hp j) hj
    exact hne (hf j u w hw)
  exact (lt_irrefl _ (ho ▸ hl))

#print axioms Point.cheaper_paired

end
end SquareAxes
