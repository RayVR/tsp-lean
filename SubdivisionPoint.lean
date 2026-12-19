import RailRoutes
import PermutationPoint

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture RailBridge

noncomputable section

variable {I : Type}

def rails (n : ℕ) (i : I) : List (City I n) :=
  List.ofFn fun t : Fin (n + 1) ↦ (i, t)

@[simp] theorem rails_length (n : ℕ) (i : I) : (rails n i).length = n + 1 := by
  simp [rails]

theorem rails_cover (n : ℕ) (v : City I n) : ∃ i, v ∈ rails n i := by
  refine ⟨v.1, ?_⟩
  rw [rails, List.mem_ofFn']
  exact ⟨v.2, rfl⟩

private theorem rails_nodup (n : ℕ) (i : I) : (rails n i).Nodup := by
  rw [rails, List.nodup_ofFn]
  intro s t h
  exact Fin.ext (congrArg (fun v ↦ v.2.val) h)

private theorem rails_disjoint (n : ℕ) {i j : I} (hij : i ≠ j) :
    (rails n i).Disjoint (rails n j) := by
  rw [List.disjoint_left]
  intro v hi hj
  rw [rails, List.mem_ofFn'] at hi hj
  obtain ⟨s, rfl⟩ := hi
  obtain ⟨t, ht⟩ := hj
  exact hij (congrArg Prod.fst ht).symm

theorem line_ofFn {V : Type} (c : V → V → ℝ) :
    ∀ {n : ℕ} (v : Fin (n + 1) → V),
      line c (List.ofFn v) = ∑ s : Fin n, c (v s.castSucc) (v s.succ)
  | 0, v => by simp [List.ofFn_zero, line]
  | n + 1, v => by
      rw [List.ofFn_succ]
      have htail : List.ofFn (fun i : Fin (n + 1) => v i.succ) =
          v 1 :: List.ofFn (fun i : Fin n => v i.succ.succ) := by
        rw [List.ofFn_succ]
        rfl
      rw [htail]
      simp only [line]
      rw [← htail]
      rw [line_ofFn c (fun i : Fin (n + 1) => v i.succ), Fin.sum_univ_succ]
      congr 1

theorem portCity_rails (r : City I n) (p : I × Bool) :
    portCity r (rails n) p = tip n p := by
  obtain ⟨i, b⟩ := p
  cases b with
  | false => simp [portCity, RailMixture.H, rails, tip]
  | true =>
      change (rails n i).getLast?.getD r = (i, Fin.last n)
      rw [List.getLast?_eq_getLast_of_ne_nil (by simp [rails])]
      simp only [Option.getD_some]
      simpa [rails] using
        (List.getLast_ofFn_succ (fun t : Fin (n + 1) ↦ (i, t)))

def Value [Fintype I] {n : ℕ} (r : City I n) (R : Equiv.Perm (I × Bool))
    (x : City I n → City I n → ℝ) : Prop :=
  ∀ c, (∀ a b, c a b = c b a) →
    objective c x = (∑ i, line c (rails n i)) + portSum r (rails n) R c / 2

theorem uniform_rail_point {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {n : ℕ} (hn : 1 ≤ n) (r : City I n)
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card) :
    ∃ x, SubtourFeasible x ∧ Value r R x := by
  have hL (i : I) : 2 ≤ (rails n i).length := by
    rw [rails_length]
    omega
  exact RailBridge.exists_factor_point r (rails n)
    (rails_nodup n) (fun _ _ ↦ rails_disjoint n) (rails_cover n) hL R hR h4

theorem Value.le [Fintype I] {n : ℕ} {r : City I n} {R : Equiv.Perm (I × Bool)}
    {x : City I n → City I n → ℝ} (hvalue : Value r R x) :
      ∀ (w : I → ℝ) c, (∀ a b, c a b = c b a) →
        (∀ p, c (tip n p) (tip n (R p)) = 0) →
        (∀ i (s : Fin n), c (i, s.castSucc) (i, s.succ) ≤ w i) →
        objective c x ≤ ∑ i, (n : ℝ) * w i := by
  intro w c hc hcap hedge
  rw [hvalue c hc]
  have hports : portSum r (rails n) R c = 0 := by
    simp [portSum, portCity_rails, hcap]
  rw [hports, zero_div, add_zero]
  apply sum_le_sum
  intro i _
  rw [rails, line_ofFn]
  simpa using sum_le_sum (s := univ) (fun s _ => hedge i s)

#print axioms RailBridge.Subdivision.uniform_rail_point

end

end RailBridge.Subdivision
