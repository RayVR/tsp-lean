import TripleWeights

/-!
# Degree and subset bounds after contraction

Two vertex sets use the same labels. One label has a smaller count on the second set.
The triple tensor loses two units for each deleted vertex at three copies of that label.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V W Z : Type} [Fintype V] [Fintype W] [DecidableEq Z]
variable {U : V → V → V → ℝ} {T : W → W → W → ℝ}
variable {p : V → Z} {g : W → Z} {u : Z}

private theorem count_labels (p : V → Z) (A : Finset Z) :
    (∑ v, if p v ∈ A then 1 else 0 : ℕ) = (univ.filter fun v => p v ∈ A).card := by
  simp [← sum_filter]

private theorem label_mass (U : V → V → V → ℝ) (p : V → Z) (A : Finset Z) :
    payment U (fun a b c => if p a ∈ A ∧ p b ∈ A ∧ p c ∈ A then 1 else 0) =
      tripleMass U (univ.filter fun v => p v ∈ A) := by
  simp only [payment,tripleMass,ite_mul,one_mul,zero_mul,ite_and,sum_ite_irrel,
    sum_const_zero,sum_filter]

private theorem label_degree (U : V → V → V → ℝ) (p : V → Z) (z : Z) :
    payment U (fun a _ _ => if p a = z then 1 else 0) =
      ∑ v ∈ univ.filter (fun v => p v = z), ∑ a, used U v a := by
  simp only [payment,used,ite_mul,one_mul,zero_mul,sum_ite_irrel,sum_const_zero,sum_filter]

theorem transport_degree {k : ℕ} (hu : TripleWeights U)
    (hn : ∀ q : Z → ℕ, (∑ a, q (p a)) = (∑ b, q (g b)) + k * q u)
    (hp : ∀ f : Z → Z → Z → ℝ,
      payment T (fun a b c => f (g a) (g b) (g c)) =
        payment U (fun a b c => f (p a) (p b) (p c)) -
          2 * k * f u u u)
    (ht : ∀ a b, g a = g b → (∑ c, used T a c) = ∑ c, used T b c)
    (w : W) : ∑ c, used T w c = 2 := by
  let P := univ.filter fun v => p v = g w
  let G := univ.filter fun v => g v = g w
  have hc : P.card = G.card + if u = g w then k else 0 := by
    have hx := hn (fun i => if i ∈ ({g w} : Finset Z) then 1 else 0)
    rw [count_labels, count_labels] at hx
    simpa only [mem_singleton, mul_ite, mul_one, mul_zero] using hx
  have he := hp (fun i _ _ => if i = g w then 1 else 0)
  rw [label_degree, label_degree] at he
  have hs : (∑ a ∈ G, ∑ c, used T a c) = ∑ _ ∈ G, ∑ c, used T w c :=
    sum_congr rfl fun a ha => ht a w (mem_filter.mp ha).2
  change (∑ a ∈ G, ∑ c, used T a c) = (∑ a ∈ P, ∑ c, used U a c) - _ at he
  simp only [hs, hu.degree, sum_const, nsmul_eq_mul, hc, Nat.cast_add,
    Nat.cast_ite, Nat.cast_zero] at he
  have hg : 0 < (G.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show G.Nonempty from ⟨w, by simp [G]⟩)
  apply mul_left_cancel₀ hg.ne'
  split_ifs at he <;> linarith

theorem transport_defect [DecidableEq W] {k : ℕ} (hu : TripleWeights U)
    (hn : ∀ q : Z → ℕ, (∑ a, q (p a)) = (∑ b, q (g b)) + k * q u)
    (hp : ∀ f : Z → Z → Z → ℝ,
      payment T (fun a b c => f (g a) (g b) (g c)) =
        payment U (fun a b c => f (p a) (p b) (p c)) -
          2 * k * f u u u)
    (hi : ∀ a b, g a = g b → g a ≠ u → a = b)
    (S : Finset W) (hs : 2 ≤ S.card) (ht : S.card < Fintype.card W)
    (hr : Disjoint S (univ.filter fun v => g v = u) ∨
        (univ.filter fun v => g v = u) ⊆ S) : defect T S ≤ 0 := by
  let A := S.image g
  have hs' : univ.filter (fun w => g w ∈ A) = S := by
    ext w
    simp only [mem_filter, mem_univ, true_and, A, mem_image]
    refine ⟨?_, fun hw => ⟨w, hw, rfl⟩⟩
    rintro ⟨v, hv, he⟩
    by_cases heq : g v = u
    · rcases hr with hd | hr
      · exact (disjoint_left.mp hd hv (by simp [heq])).elim
      · exact hr (by simp [← he, heq])
    exact hi v w he heq ▸ hv
  let X := univ.filter fun a => p a ∈ A
  have hc : X.card = S.card + if u ∈ A then k else 0 := by
    simpa only [count_labels, hs', mul_ite, mul_one, mul_zero] using
      hn (fun i => if i ∈ A then 1 else 0)
  have hv : Fintype.card V = Fintype.card W + k := by
    simpa using hn (fun _ => 1)
  have hx := hu.sparse X (by omega) (by
    intro heq
    have := congrArg card heq
    rw [card_univ] at this
    split_ifs at hc <;> omega)
  have he := hp (fun i j l => if i ∈ A ∧ j ∈ A ∧ l ∈ A then 1 else 0)
  rw [label_mass, label_mass, hs'] at he
  change tripleMass T S = tripleMass U X - _ at he
  unfold defect
  rw [hc] at hx
  by_cases ha : u ∈ A <;> simp [ha] at he hx <;> linarith

#print axioms transport_degree
#print axioms transport_defect
end
end FractionalCuts
