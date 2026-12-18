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

private def leftIndex (K : List V) (j : Fin (K.length - 1)) : Fin K.length :=
  ⟨j.val, by omega⟩

private def rightIndex (K : List V) (j : Fin (K.length - 1)) : Fin K.length :=
  ⟨j.val + 1, by omega⟩

private theorem line_eq_sum_get {V : Type} (c : V → V → ℝ) : ∀ K : List V,
    (∑ j : Fin (K.length - 1),
      c (K.get (leftIndex K j)) (K.get (rightIndex K j))) = line c K := by
  intro K
  induction K with
  | nil => simp [line]
  | cons a K ih =>
      cases K with
      | nil => simp [line]
      | cons b K =>
          change (∑ j : Fin (K.length + 1),
            c ((a :: b :: K).get ⟨j, by
                change j.val < K.length + 2
                omega⟩)
              ((a :: b :: K).get ⟨j + 1, by
                change j.val + 1 < K.length + 2
                omega⟩)) = _
          rw [Fin.sum_univ_succ]
          simp only [List.get_cons_zero, Fin.val_zero, zero_add, List.get_cons_succ,
            Fin.val_succ, line, leftIndex, rightIndex]
          congr 1

private theorem portCity_rails (r : City I n) (p : I × Bool) :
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
    {n : ℕ} (hn : 2 ≤ n) (r : City I n)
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
    unfold portSum
    apply Finset.sum_eq_zero
    intro p _
    rw [portCity_rails, portCity_rails, hcap]
  rw [hports, zero_div, add_zero]
  apply Finset.sum_le_sum
  intro i _
  rw [← line_eq_sum_get]
  have hedge' (j : Fin ((rails n i).length - 1)) :
      c ((rails n i).get (leftIndex _ j)) ((rails n i).get (rightIndex _ j)) ≤ w i := by
    let s : Fin n := ⟨j.val, by simpa [rails] using j.isLt⟩
    change c ((List.ofFn fun t : Fin (n + 1) ↦ (i, t)).get _)
      ((List.ofFn fun t : Fin (n + 1) ↦ (i, t)).get _) ≤ w i
    simp only [List.get_ofFn]
    simpa [s] using hedge i s
  have h := Finset.sum_le_card_nsmul univ
    (fun j : Fin ((rails n i).length - 1) ↦
      c ((rails n i).get (leftIndex _ j)) ((rails n i).get (rightIndex _ j)))
    (w i) (fun j _ ↦ hedge' j)
  simpa [rails, nsmul_eq_mul] using h

#print axioms RailBridge.Subdivision.uniform_rail_point

end

end RailBridge.Subdivision
