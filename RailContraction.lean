import VariableRails
import RailWalkBudget

/-!
# Contraction of variable rails

A long rail contracts onto its first uniform steps. Edge tables and walk
budgets descend through this contraction.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

noncomputable section

variable {A B I : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

def pushTable [AddCommMonoid α] (p : A → B) (f : A → A → α)
    (u v : B) : α :=
  if u = v then 0 else
    ∑ a ∈ univ.filter (fun a => p a = u),
      ∑ b ∈ univ.filter (fun b => p b = v), f a b

omit [DecidableEq A] [Fintype B] in
theorem pushTable_symm [AddCommMonoid α] (p : A → B)
    (f : A → A → α) (hf : ∀ a b, f a b = f b a) :
    ∀ u v, pushTable p f u v = pushTable p f v u := by
  intro u v
  by_cases huv : u = v
  · simp [pushTable, huv]
  rw [pushTable, if_neg huv, pushTable, if_neg (Ne.symm huv)]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  exact hf a b

omit [DecidableEq A] in
theorem railCut_pushTable (p : A → B) (f : A → A → ℕ)
    (g : B → Bool) :
    railCut (pushTable p f) g = railCut f (g ∘ p) := by
  let S : Finset B := univ.filter fun u => g u = true
  let T : Finset B := univ.filter fun v => g v = false
  have hne (u : B) (hu : u ∈ S) (v : B) (hv : v ∈ T) : u ≠ v := by
    intro huv
    subst v
    have htrue := (mem_filter.mp hu).2
    have hfalse := (mem_filter.mp hv).2
    simp_all
  change (∑ u ∈ S, ∑ v ∈ T, pushTable p f u v) =
    ∑ a ∈ univ.filter (fun a => g (p a) = true),
      ∑ b ∈ univ.filter (fun b => g (p b) = false), f a b
  unfold pushTable
  have hexpand :
      (∑ u ∈ S, ∑ v ∈ T,
        if u = v then 0 else
          ∑ a ∈ univ.filter (fun a => p a = u),
            ∑ b ∈ univ.filter (fun b => p b = v), f a b) =
      ∑ u ∈ S, ∑ v ∈ T,
        ∑ a ∈ univ.filter (fun a => p a = u),
          ∑ b ∈ univ.filter (fun b => p b = v), f a b := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    rw [if_neg (hne u hu v hv)]
  rw [hexpand]
  calc
    _ = ∑ u ∈ S, ∑ a ∈ univ.filter (fun a => p a = u),
        ∑ v ∈ T, ∑ b ∈ univ.filter (fun b => p b = v), f a b := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
    _ = ∑ u ∈ S, ∑ a ∈ univ.filter (fun a => p a = u),
        ∑ b ∈ univ.filter (fun b => p b ∈ T), f a b := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro a _
      exact sum_fiberwise_eq_sum_filter univ T p (fun b => f a b)
    _ = ∑ a ∈ univ.filter (fun a => p a ∈ S),
        ∑ b ∈ univ.filter (fun b => p b ∈ T), f a b :=
      sum_fiberwise_eq_sum_filter univ S p
        (fun a => ∑ b ∈ univ.filter (fun b => p b ∈ T), f a b)
    _ = _ := by simp [S, T]

omit [DecidableEq A] [Fintype B] in
theorem pushTable_sum {J : Type} [Fintype J] (p : A → B)
    (f : J → A → A → ℕ) (u v : B) :
    ∑ j, pushTable p (f j) u v = pushTable p (fun a b => ∑ j, f j a b) u v := by
  by_cases huv : u = v
  · simp [pushTable, huv]
  simp only [pushTable, huv, if_false]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

omit [DecidableEq A] [Fintype B] in
theorem pushTable_mono {f h : A → A → ℝ} (p : A → B)
    (hfh : ∀ a b, f a b ≤ h a b) : ∀ u v, pushTable p f u v ≤ pushTable p h u v := by
  intro u v
  by_cases huv : u = v
  · simp [pushTable, huv]
  simp only [pushTable, huv, if_false]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => hfh a b

omit [DecidableEq A] [Fintype B] in
theorem pushTable_smul (p : A → B) (c : ℝ) (f : A → A → ℝ) :
    ∀ u v, pushTable p (fun a b => c * f a b) u v = c * pushTable p f u v := by
  intro u v
  by_cases huv : u = v
  · simp [pushTable, huv]
  simp [pushTable, huv, mul_sum]

omit [DecidableEq A] [Fintype B] in
theorem pushTable_natCast (p : A → B) (f : A → A → ℕ) :
    ∀ u v, ((pushTable p f u v : ℕ) : ℝ) =
      pushTable p (fun a b => (f a b : ℝ)) u v := by
  intro u v
  by_cases huv : u = v
  · simp [pushTable, huv]
  simp [pushTable, huv]

omit [DecidableEq A] in
theorem objective_pushTable (p : A → B) (c : B → B → ℝ)
    (hc : ∀ u, c u u = 0) (x : A → A → ℝ) :
    objective c (pushTable p x) = objective (fun a b => c (p a) (p b)) x := by
  unfold objective
  congr 1
  calc
    _ = ∑ u, ∑ v,
        ∑ a ∈ univ.filter (fun a => p a = u),
          ∑ b ∈ univ.filter (fun b => p b = v), c (p a) (p b) * x a b := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      by_cases huv : u = v
      · subst v
        rw [pushTable, if_pos rfl, hc, zero_mul]
        symm
        apply sum_eq_zero
        intro a ha
        apply sum_eq_zero
        intro b hb
        rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2, hc]
        simp
      · rw [pushTable, if_neg huv, mul_sum]
        apply sum_congr rfl
        intro a ha
        rw [mul_sum]
        apply sum_congr rfl
        intro b hb
        rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]
    _ = ∑ a, ∑ b, c (p a) (p b) * x a b := by
      rw [sum_comm]
      simp_rw [sum_fiberwise univ p]
      rw [sum_comm]
      simp_rw [sum_fiberwise univ p]

omit [DecidableEq A] in
theorem walkBudget_push (p : A → B) (hp : Function.Surjective p)
    {x : A → A → ℝ} {k : ℕ} (hw : WalkBudget x k) :
    WalkBudget (pushTable p x) k := by
  obtain ⟨f, hsymm, hcut, hbudget⟩ := hw
  let h : Fin (3 * k) → B → B → ℕ := fun j => pushTable p (f j)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro j u v
    exact pushTable_symm p (f j) (hsymm j) u v
  · intro j g hg
    have hpull : PathSubtour.Nonconstant (g ∘ p) := by
      obtain ⟨u, v, huv⟩ := hg
      obtain ⟨a, rfl⟩ := hp u
      obtain ⟨b, rfl⟩ := hp v
      exact ⟨a, b, huv⟩
    simpa only [h, railCut_pushTable] using hcut j (g ∘ p) hpull
  · intro u v
    rw [show (∑ j, h j u v) = pushTable p (fun a b => ∑ j, f j a b) u v from
      pushTable_sum p f u v]
    rw [pushTable_natCast]
    calc
      pushTable p (fun a b => ((∑ j, f j a b : ℕ) : ℝ)) u v ≤
          pushTable p (fun a b => 4 * k * x a b) u v :=
        pushTable_mono p (fun a b => hbudget a b) u v
      _ = 4 * k * pushTable p x u v := pushTable_smul p (4 * k) x u v

variable [Fintype I] [DecidableEq I] {L : I → ℕ} {n k : ℕ}

def contractCity (u : VarCity L) : City I n :=
  (u.1, ⟨min u.2.val n, Nat.lt_succ_iff.mpr (min_le_right _ _)⟩)

omit [Fintype I] [DecidableEq I] in
theorem contractCity_surjective (hL : ∀ i, n ≤ L i) :
    Function.Surjective (contractCity (L := L) (n := n)) := by
  rintro ⟨i, s⟩
  refine ⟨⟨i, ⟨s.val, ?_⟩⟩, ?_⟩
  · exact lt_of_lt_of_le s.isLt (Nat.succ_le_succ (hL i))
  · change (i, ⟨min s.val n, _⟩) = (i, s)
    congr 1
    apply Fin.ext
    simp [contractCity, Nat.min_eq_left (Nat.le_of_lt_succ s.isLt)]

omit [Fintype I] [DecidableEq I] in
theorem contractCity_varTip (hL : ∀ i, n ≤ L i) (p : I × Bool) :
    contractCity (varTip L p) = tip n p := by
  obtain ⟨i, b⟩ := p
  cases b
  · simp [contractCity, varTip, tip]
  · change (i, ⟨min (L i) n, _⟩) = (i, Fin.last n)
    congr 1
    apply Fin.ext
    simp [contractCity, varTip, tip, Nat.min_eq_right (hL i)]

omit [Fintype I] [DecidableEq I] in
theorem line_contractCity (hL : ∀ i, n ≤ L i) (c : City I n → City I n → ℝ)
    (hc : ∀ u, c u u = 0) (i : I) :
    line (fun u v => c (contractCity u) (contractCity v)) (varRails L i) =
      line c (rails n i) := by
  rw [varRails, line_ofFn, rails, line_ofFn]
  let q : ℕ → City I n := fun t =>
    (i, ⟨min t n, Nat.lt_succ_iff.mpr (min_le_right _ _)⟩)
  have hleft :
      (∑ s : Fin (L i), c (contractCity ⟨i, s.castSucc⟩)
        (contractCity ⟨i, s.succ⟩)) =
      ∑ s : Fin (L i), c (q s.val) (q (s.val + 1)) := by
    rfl
  have hright : (∑ s : Fin n, c (i, s.castSucc) (i, s.succ)) =
      ∑ s : Fin n, c (q s.val) (q (s.val + 1)) := by
    apply sum_congr rfl
    intro s _
    have hs : s.val < n := s.isLt
    apply congrArg₂ c
    · dsimp [q]
      apply congrArg (fun t : Fin (n + 1) => (i, t))
      apply Fin.ext
      simp [Nat.min_eq_left hs.le]
    · dsimp [q]
      apply congrArg (fun t : Fin (n + 1) => (i, t))
      apply Fin.ext
      simp [Nat.min_eq_left (by omega : s.val + 1 ≤ n)]
  rw [hleft, hright]
  rw [Fin.sum_univ_eq_sum_range (fun t => c (q t) (q (t + 1))) (L i),
    Fin.sum_univ_eq_sum_range (fun t => c (q t) (q (t + 1))) n]
  have hsplit : L i = n + (L i - n) := (Nat.add_sub_of_le (hL i)).symm
  rw [hsplit, sum_range_add]
  suffices (∑ t ∈ range (L i - n), c (q (n + t)) (q (n + t + 1))) = 0 by
    rw [this, add_zero]
  apply sum_eq_zero
  intro t _
  have h₀ : n ≤ n + t := Nat.le_add_right n t
  have h₁ : n ≤ n + t + 1 := h₀.trans (Nat.le_succ _)
  simp [q, Nat.min_eq_right h₀, Nat.min_eq_right h₁, hc]

theorem walkBudget_contractTable (hL : ∀ i, n ≤ L i)
    {x : VarCity L → VarCity L → ℝ} (hw : WalkBudget x k) :
    WalkBudget (pushTable (contractCity (L := L) (n := n)) x) k :=
  walkBudget_push (contractCity (L := L) (n := n)) (contractCity_surjective hL) hw

theorem objective_contract_eq (hL : ∀ i, n ≤ L i)
    {r : VarCity L} {R : Equiv.Perm (I × Bool)}
    {x : VarCity L → VarCity L → ℝ} {y : City I n → City I n → ℝ}
    (hv : VarValue r R x) (hyv : Value (contractCity r) R y)
    (c : City I n → City I n → ℝ) (hc : ∀ u v, c u v = c v u)
    (hd : ∀ u, c u u = 0) :
    objective c (pushTable (contractCity (L := L) (n := n)) x) = objective c y := by
  let d : VarCity L → VarCity L → ℝ :=
    fun u v => c (contractCity u) (contractCity v)
  have hdsymm : ∀ u v, d u v = d v u := by
    intro u v
    exact hc _ _
  rw [objective_pushTable _ c hd x]
  rw [hv d hdsymm, hyv c hc]
  have hlines : (∑ i, line d (varRails L i)) = ∑ i, line c (rails n i) := by
    apply sum_congr rfl
    intro i _
    exact line_contractCity hL c hd i
  have hports : portSum r (varRails L) R d =
      portSum (contractCity r) (rails n) R c := by
    unfold portSum
    apply sum_congr rfl
    intro p _
    rw [portCity_varRails, portCity_varRails, portCity_rails, portCity_rails]
    exact congrArg₂ c (contractCity_varTip hL p) (contractCity_varTip hL (R p))
  rw [hlines, hports]

theorem contractPoint_eq (hL : ∀ i, n ≤ L i)
    {r : VarCity L} {R : Equiv.Perm (I × Bool)}
    {x : VarCity L → VarCity L → ℝ} {y : City I n → City I n → ℝ}
    (hx : SubtourFeasible x) (hv : VarValue r R x)
    (hy : SubtourFeasible y) (hyv : Value (contractCity r) R y) :
    pushTable (contractCity (L := L) (n := n)) x = y := by
  funext u v
  by_cases huv : u = v
  · subst v
    rw [pushTable]
    simp [hy.diag_zero]
  have hd : ∀ w, edgeInd u v w w = 0 := by
    intro w
    by_cases hwu : w = u <;> by_cases hwv : w = v <;>
      simp [edgeInd, hwu, hwv, huv, Ne.symm huv]
  have heq := objective_contract_eq hL hv hyv (edgeInd u v) (edgeInd_symm u v) hd
  rw [CutObjectives.objective_edge_value
      (pushTable_symm _ x hx.symm) u v,
    CutObjectives.objective_edge_value hy.symm u v] at heq
  exact heq

theorem walkBudget_contract (hL : ∀ i, n ≤ L i)
    {r : VarCity L} {R : Equiv.Perm (I × Bool)}
    {x : VarCity L → VarCity L → ℝ} {y : City I n → City I n → ℝ}
    (hx : SubtourFeasible x) (hv : VarValue r R x)
    (hy : SubtourFeasible y) (hyv : Value (contractCity r) R y)
    (hw : WalkBudget x k) : WalkBudget y k := by
  rw [← contractPoint_eq hL hx hv hy hyv]
  exact walkBudget_contractTable hL hw

#print axioms walkBudget_contract

end

end RailBridge.Subdivision
