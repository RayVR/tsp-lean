import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
Odd-parity bound by induction on contexts.
-/

namespace OddDefect

section Definitions

variable {I X : Type*} [Fintype I] [DecidableEq I]

/-- Loss at vertex `u` for subset `R` in context `s`. -/
def loss (vertGap diag : X → I → ℝ) (horiz : X → I → I → ℝ)
    (s : X) (R : Finset I) (u : I) : ℝ :=
  vertGap s u + diag s u + ∑ v ∈ Rᶜ, horiz s u v

/-- Hypotheses for the odd-parity bound. -/
structure Hypotheses
    (mass : X → ℝ) (vertGap diag : X → I → ℝ) (horiz : X → I → I → ℝ)
    (child : X → I → I → X) (ok : X → ℕ → Prop) : Prop where
  nonneg_mass : ∀ s d, ok s d → 0 ≤ mass s
  nonneg_vertGap : ∀ s d, ok s d → ∀ u, 0 ≤ vertGap s u
  nonneg_diag : ∀ s d, ok s d → ∀ u, 0 ≤ diag s u
  nonneg_horiz : ∀ s d, ok s d → ∀ u v, 0 ≤ horiz s u v
  horiz_symm : ∀ s d, ok s d → ∀ u v, horiz s u v = horiz s v u
  horiz_diag : ∀ s d, ok s d → ∀ u, horiz s u u = 0
  row_sum : ∀ s d, ok s d → ∀ u,
    ∑ v : I, horiz s u v = mass s + vertGap s u - diag s u
  child_ok : ∀ s d, ok s (d + 1) → ∀ u v, v ≠ u → ok (child s u v) d
  child_vertGap : ∀ s d, ok s (d + 1) → ∀ u v, v ≠ u → vertGap (child s u v) u = 0
  child_horiz : ∀ s d, ok s (d + 1) → ∀ u v, v ≠ u →
    horiz (child s u v) u v = mass (child s u v)
  mass_le_split : ∀ s d, ok s (d + 1) → ∀ R : Finset I, ∀ u ∈ R,
    mass s ≤ loss vertGap diag horiz s R u + ∑ v ∈ R.erase u, mass (child s u v)
  loss_sum_le : ∀ s d, ok s (d + 1) → ∀ R : Finset I, ∀ u ∈ R, ∀ i, i ≠ u →
    ∑ v ∈ R.erase u, loss vertGap diag horiz (child s u v) R i ≤
      loss vertGap diag horiz s R i

/-- On `Finset.univ`, the loss at `u` is equal to `vertGap s u + diag s u`. -/
theorem loss_univ (vertGap diag : X → I → ℝ) (horiz : X → I → I → ℝ) (s : X) (u : I) :
    loss vertGap diag horiz s Finset.univ u = vertGap s u + diag s u := by
  simp [loss]

end Definitions

section Main

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable {mass : X → ℝ} {vertGap diag : X → I → ℝ} {horiz : X → I → I → ℝ}
variable {child : X → I → I → X} {ok : X → ℕ → Prop}

private theorem loss_erase_erase (vertGap diag : X → I → ℝ) (horiz : X → I → I → ℝ)
    (c : X) {R : Finset I} {u v : I} (hu : u ∈ R) (hv : v ∈ R.erase u) (i : I) :
    loss vertGap diag horiz c ((R.erase u).erase v) i =
      loss vertGap diag horiz c R i + horiz c i u + horiz c i v := by
  have hne : v ≠ u := (Finset.mem_erase.mp hv).1
  have hvR : v ∈ R := (Finset.mem_erase.mp hv).2
  have hcompl : ((R.erase u).erase v)ᶜ = insert v (insert u Rᶜ) := by
    ext w
    simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
    by_cases hwv : w = v <;> by_cases hwu : w = u <;> simp [hwv, hwu]
  have hvnot : v ∉ insert u Rᶜ := by
    simp [hne, hvR]
  have hunot : u ∉ Rᶜ := by
    simp [hu]
  unfold loss
  rw [hcompl, Finset.sum_insert hvnot, Finset.sum_insert hunot]
  rw [add_left_comm (horiz c i v), ← add_assoc, ← add_assoc,
    add_right_comm (vertGap c i + diag c i + horiz c i u),
    add_right_comm (vertGap c i + diag c i)]

private theorem sum_horiz_le_vertGap
    (h : Hypotheses mass vertGap diag horiz child ok)
    {c : X} {d : ℕ} (hok : ok c d) {S : Finset I} {a b : I}
    (hb : b ∉ S) (hfull : horiz c a b = mass c) :
    ∑ i ∈ S, horiz c i a ≤ vertGap c a := by
  have hsub : S ⊆ Finset.univ.erase b := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun heq => hb (heq ▸ hi), Finset.mem_univ i⟩
  have hsymm : ∑ i ∈ S, horiz c i a = ∑ i ∈ S, horiz c a i :=
    Finset.sum_congr rfl fun i _ => h.horiz_symm c d hok i a
  have hle : ∑ i ∈ S, horiz c a i ≤ ∑ i ∈ Finset.univ.erase b, horiz c a i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => h.nonneg_horiz c d hok a i
  have hsplit :
      horiz c a b + ∑ i ∈ Finset.univ.erase b, horiz c a i = ∑ i : I, horiz c a i :=
    Finset.add_sum_erase Finset.univ (fun i => horiz c a i) (Finset.mem_univ b)
  have hrow : ∑ i : I, horiz c a i = mass c + vertGap c a - diag c a :=
    h.row_sum c d hok a
  have hrem : ∑ i ∈ Finset.univ.erase b, horiz c a i = vertGap c a - diag c a := by
    rw [hfull, hrow, add_sub_assoc] at hsplit
    exact add_left_cancel hsplit
  have hdiag : vertGap c a - diag c a ≤ vertGap c a :=
    sub_le_self _ (h.nonneg_diag c d hok a)
  rw [hsymm]
  exact le_trans hle (hrem ▸ hdiag)

private theorem vertGap_le_loss
    (h : Hypotheses mass vertGap diag horiz child ok)
    {c : X} {d : ℕ} (hok : ok c d) (R : Finset I) (v : I) :
    vertGap c v ≤ loss vertGap diag horiz c R v := by
  unfold loss
  rw [add_assoc]
  exact le_add_of_nonneg_right
    (add_nonneg (h.nonneg_diag c d hok v)
      (Finset.sum_nonneg fun w _ => h.nonneg_horiz c d hok v w))

private theorem mass_le_loss_singleton
    (h : Hypotheses mass vertGap diag horiz child ok)
    {s : X} {d : ℕ} (hok : ok s d) (u : I) :
    mass s ≤ loss vertGap diag horiz s {u} u := by
  have hcompl : ({u} : Finset I)ᶜ = Finset.univ.erase u := by
    ext v
    simp
  have hsplit :
      horiz s u u + ∑ v ∈ Finset.univ.erase u, horiz s u v = ∑ v : I, horiz s u v :=
    Finset.add_sum_erase Finset.univ (fun v => horiz s u v) (Finset.mem_univ u)
  have hsum : ∑ v ∈ Finset.univ.erase u, horiz s u v = mass s + vertGap s u - diag s u := by
    rw [h.horiz_diag s d hok u, zero_add, h.row_sum s d hok u] at hsplit
    exact hsplit
  have hvg : 0 ≤ vertGap s u := h.nonneg_vertGap s d hok u
  unfold loss
  rw [hcompl, hsum, add_assoc, add_comm (diag s u), sub_add_cancel, add_left_comm]
  exact le_add_of_nonneg_right (add_nonneg hvg hvg)

/-- Each step removes two vertices. The last set can have a different loss bound. -/
theorem mass_le_sum_loss_from
    (h : Hypotheses mass vertGap diag horiz child ok)
    (b : ℕ) (hbase : ∀ (s : X) (R : Finset I), ok s 0 → R.card = b →
      mass s ≤ ∑ i ∈ R, loss vertGap diag horiz s R i)
    (d : ℕ) (R : Finset I) (s : X) (hok : ok s d) (hcard : R.card = 2 * d + b) :
    mass s ≤ ∑ i ∈ R, loss vertGap diag horiz s R i := by
  induction d generalizing R s with
  | zero => exact hbase s R hok (by simpa using hcard)
  | succ d ih =>
    have hneR : R.Nonempty := Finset.card_pos.mp (by omega)
    rcases hneR with ⟨u, hu⟩
    have hchild : ∀ v ∈ R.erase u,
        mass (child s u v) ≤ ∑ i ∈ R.erase u, loss vertGap diag horiz (child s u v) R i := by
      intro v hv
      set c := child s u v
      set R' := (R.erase u).erase v
      have hne : v ≠ u := (Finset.mem_erase.mp hv).1
      have hc_ok : ok c d := h.child_ok s d hok u v hne
      have hcard' : R'.card = 2 * d + b := by
        rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, hcard]
        omega
      have hexpand :
          ∑ i ∈ R', loss vertGap diag horiz c R' i =
            (∑ i ∈ R', loss vertGap diag horiz c R i) +
              (∑ i ∈ R', horiz c i u) + ∑ i ∈ R', horiz c i v := by
        rw [Finset.sum_congr rfl fun i _ => loss_erase_erase vertGap diag horiz c hu hv i]
        simp only [Finset.sum_add_distrib]
      have hvnot : v ∉ R' := Finset.not_mem_erase v (R.erase u)
      have hunot : u ∉ R' := fun hmem => Finset.not_mem_erase u R (Finset.mem_of_mem_erase hmem)
      have hsum_u : ∑ i ∈ R', horiz c i u ≤ 0 := by
        calc ∑ i ∈ R', horiz c i u
            ≤ vertGap c u := sum_horiz_le_vertGap h hc_ok hvnot (h.child_horiz s d hok u v hne)
          _ = 0 := h.child_vertGap s d hok u v hne
      have hsum_v : ∑ i ∈ R', horiz c i v ≤ loss vertGap diag horiz c R v := by
        have hfull_vu : horiz c v u = mass c :=
          (h.horiz_symm c d hc_ok v u).trans (h.child_horiz s d hok u v hne)
        exact le_trans (sum_horiz_le_vertGap h hc_ok hunot hfull_vu)
          (vertGap_le_loss h hc_ok R v)
      calc mass c
          ≤ ∑ i ∈ R', loss vertGap diag horiz c R' i := ih R' c hc_ok hcard'
        _ = (∑ i ∈ R', loss vertGap diag horiz c R i) +
              (∑ i ∈ R', horiz c i u) + ∑ i ∈ R', horiz c i v := hexpand
        _ ≤ (∑ i ∈ R', loss vertGap diag horiz c R i) + 0 + loss vertGap diag horiz c R v :=
              add_le_add (add_le_add_left hsum_u _) hsum_v
        _ = loss vertGap diag horiz c R v + ∑ i ∈ R', loss vertGap diag horiz c R i := by
              rw [add_zero, add_comm]
        _ = ∑ i ∈ R.erase u, loss vertGap diag horiz c R i :=
              Finset.add_sum_erase (R.erase u) (fun i => loss vertGap diag horiz c R i) hv
    have hsum_children :
        ∑ v ∈ R.erase u, mass (child s u v) ≤
          ∑ i ∈ R.erase u, loss vertGap diag horiz s R i := by
      calc ∑ v ∈ R.erase u, mass (child s u v)
          ≤ ∑ v ∈ R.erase u, ∑ i ∈ R.erase u, loss vertGap diag horiz (child s u v) R i :=
            Finset.sum_le_sum fun v hv => hchild v hv
        _ = ∑ i ∈ R.erase u, ∑ v ∈ R.erase u, loss vertGap diag horiz (child s u v) R i :=
            Finset.sum_comm
        _ ≤ ∑ i ∈ R.erase u, loss vertGap diag horiz s R i :=
            Finset.sum_le_sum fun i hi =>
              h.loss_sum_le s d hok R u hu i (Finset.ne_of_mem_erase hi)
    calc mass s
        ≤ loss vertGap diag horiz s R u + ∑ v ∈ R.erase u, mass (child s u v) :=
          h.mass_le_split s d hok R u hu
      _ ≤ loss vertGap diag horiz s R u + ∑ i ∈ R.erase u, loss vertGap diag horiz s R i :=
          add_le_add_left hsum_children _
      _ = ∑ i ∈ R, loss vertGap diag horiz s R i :=
          Finset.add_sum_erase R (fun i => loss vertGap diag horiz s R i) hu

/-- On an odd set `R`, the mass is less than or equal to the sum of vertex losses. -/
theorem mass_le_sum_loss
    (h : Hypotheses mass vertGap diag horiz child ok)
    (d : ℕ) (R : Finset I) (s : X) (hok : ok s d) (hcard : R.card = 2 * d + 1) :
    mass s ≤ ∑ i ∈ R, loss vertGap diag horiz s R i := by
  refine mass_le_sum_loss_from h 1 ?_ d R s hok hcard
  intro c A hc ha
  rcases Finset.card_eq_one.mp ha with ⟨u,rfl⟩
  rw [Finset.sum_singleton]
  exact mass_le_loss_singleton h hc u

/-- On an odd index set, the mass is less than or equal to the sum of vertical gaps and diagonal weights. -/
theorem mass_le_sum_univ
    (h : Hypotheses mass vertGap diag horiz child ok)
    (d : ℕ) (s : X) (hok : ok s d) (hcard : Fintype.card I = 2 * d + 1) :
    mass s ≤ ∑ i : I, (vertGap s i + diag s i) := by
  have hmain := mass_le_sum_loss h d Finset.univ s hok (by simpa [Finset.card_univ] using hcard)
  simpa [loss_univ] using hmain

#print axioms mass_le_sum_loss_from
#print axioms mass_le_sum_loss
#print axioms mass_le_sum_univ

end Main

end OddDefect
