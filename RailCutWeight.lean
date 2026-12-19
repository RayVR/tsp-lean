import RailOdd

/-!
# Cut weights on uniform rails

A cap-invariant cut can cross supported integer edges only on rail steps.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture RailBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}

open TourCertificate

private theorem sum_pair_indicator {V : Type} [Fintype V] [DecidableEq V]
    (A B : Finset V) (a b : V) :
    (∑ u ∈ A, ∑ v ∈ B, if a = u ∧ b = v then (1 : ℕ) else 0) =
      if a ∈ A ∧ b ∈ B then 1 else 0 := by
  have hterm (u v : V) : (if a = u ∧ b = v then (1 : ℕ) else 0) =
      if u = a then (if v = b then 1 else 0) else 0 := by
    by_cases h₁ : u = a <;> by_cases h₂ : v = b <;> simp_all [eq_comm]
  simp_rw [hterm]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;> simp [ha, hb]

theorem edgeUse_cut {V : Type} [Fintype V] [DecidableEq V]
    (g : V → Bool) (a b : V) :
    (∑ u ∈ univ.filter (fun u ↦ g u = true),
      ∑ v ∈ univ.filter (fun v ↦ g v = false), edgeUse u v a b) =
        if (g a != g b) = true then 1 else 0 := by
  simp only [edgeUse, sum_add_distrib]
  rw [sum_pair_indicator]
  have hrev :
      (∑ u ∈ univ.filter (fun u ↦ g u = true),
        ∑ v ∈ univ.filter (fun v ↦ g v = false),
          if a = v ∧ b = u then (1 : ℕ) else 0) =
        if b ∈ univ.filter (fun u ↦ g u = true) ∧
          a ∈ univ.filter (fun v ↦ g v = false) then 1 else 0 := by
    simpa [and_comm] using sum_pair_indicator
      (univ.filter (fun u ↦ g u = true)) (univ.filter (fun v ↦ g v = false)) b a
  rw [hrev]
  cases ha : g a <;> cases hb : g b <;> simp [ha, hb]

theorem rail_cut_weight (hn : 2 ≤ n)
    (hv : Value r R x) (hx : SubtourFeasible x)
    (f : City I n → City I n → ℕ) (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v)
    (g : City I n → Bool) (hg : ∀ p, g (tip n p) = g (tip n (R p))) :
    (∑ u ∈ univ.filter (fun u => g u = true),
        ∑ v ∈ univ.filter (fun v => g v = false), f u v) =
      ∑ i, ∑ s : Fin n,
        if g (i, s.castSucc) ≠ g (i, s.succ) then
          f (i, s.castSucc) (i, s.succ)
        else 0 := by
  let S : Finset (City I n) := univ.filter fun u => g u = true
  let T : Finset (City I n) := univ.filter fun u => g u = false
  let y : City I n → City I n → ℝ := fun u v => (f u v : ℝ) * x u v
  let c : City I n → City I n → ℝ :=
    fun u v => CutObjectives.delta S u v * (f u v : ℝ)
  have hy (u v) : y u v = y v u := by
    simp only [y, hf u v, hx.symm u v]
  have hc (u v) : c u v = c v u := by
    simp only [c, CutObjectives.delta_symm S u v, hf u v]
  have hT : T = Sᶜ := by
    ext u
    cases hgu : g u <;> simp [S, T, hgu]
  have hcap (p : I × Bool) : c (tip n p) (tip n (R p)) = 0 := by
    simp [c, S, CutObjectives.delta, hg p]
  have hvalue := hv c hc
  have hport : portSum r (rails n) R c = 0 := by
    unfold portSum
    apply sum_eq_zero
    intro p _
    rw [portCity_rails, portCity_rails, hcap]
  rw [hport, zero_div, add_zero] at hvalue
  have hobjective : objective c x = cutWeight y S := by
    rw [← CutObjectives.objective_delta hy S]
    unfold objective c y
    congr 1
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  have hedge (u : City I n) (hu : u ∈ S) (v : City I n) (hvT : v ∈ T) :
      y u v = (f u v : ℝ) := by
    by_cases hz : f u v = 0
    · simp [y, hz]
    have hpos : 0 < f u v := Nat.pos_of_ne_zero hz
    rcases rail_entries (rail_card r hn) hx hv u v with hzero | hone | hhalf
    · have := hsupp u v hpos
      rw [hzero] at this
      linarith
    · simp [y, hone]
    obtain ⟨p, hp⟩ := hhalf.2
    have hgu : g u = true := by simpa [S] using hu
    have hgv : g v = false := by simpa [T] using hvT
    rcases hp with ⟨hua, hvb⟩ | ⟨hua, hvb⟩
    · have heq : g u = g v := by rw [hua, hvb, hg p]
      rw [heq, hgv] at hgu
      contradiction
    · have heq : g u = g v := by rw [hua, hvb, hg p]
      rw [heq, hgv] at hgu
      contradiction
  have hcut : cutWeight y S =
      ∑ u ∈ S, ∑ v ∈ T, (f u v : ℝ) := by
    unfold cutWeight crossWeight
    rw [← hT]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv'
    exact hedge u hu v hv'
  have hline (i : I) : line c (rails n i) =
      ∑ s : Fin n,
        if g (i, s.castSucc) ≠ g (i, s.succ) then
          (f (i, s.castSucc) (i, s.succ) : ℝ)
        else 0 := by
    rw [rails, line_ofFn]
    apply sum_congr rfl
    intro s _
    simp only [c, S, CutObjectives.delta, mem_filter, mem_univ, true_and]
    cases h₁ : g (i, s.castSucc) <;> cases h₂ : g (i, s.succ) <;>
      simp [h₁, h₂]
  rw [hobjective, hcut] at hvalue
  simp_rw [hline] at hvalue
  exact_mod_cast hvalue

#print axioms rail_cut_weight

end
end RailBridge.Subdivision
