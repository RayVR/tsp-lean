import AtomicParity

/-!
# Extraction of a zero-one two-factor

Two vertex slots use two directed ports. Each remaining port uses its opposite port.
The other edges are a two-factor.
-/

namespace FactorGadget

open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Slot (V : Type) := V × Option V

/-- The output ports of one vertex. -/
def outPorts (a : V) : Finset (Slot V) :=
  (univ.erase a).image fun b => (a, some b)

/-- The possible connections of one directed port. -/
def portMates (a b : V) : Finset (Slot V) :=
  {(a, none), (a, some a), (b, some a)}

/-- The complement on opposite ports of an atom. -/
def factor (M : Slot V → Slot V → ℝ) (a b : V) : ℝ :=
  if a = b then 0 else 1 - M (a, some b) (b, some a) / 2

/-- A symmetric zero-one matrix with degree two. -/
structure TwoFactor (y : V → V → ℝ) : Prop where
  symm : ∀ a b, y a b = y b a
  diag : ∀ a, y a a = 0
  row : ∀ a, ∑ b, y a b = 2
  entries : ∀ a b, y a b = 0 ∨ y a b = 1

private theorem sum_eq_support {W : Type} [Fintype W] [DecidableEq W]
    (f : W → ℝ) (S : Finset W) (hzero : ∀ w, w ∉ S → f w = 0) :
    (∑ w, f w) = ∑ w ∈ S, f w := by
  symm
  exact Finset.sum_subset (Finset.subset_univ S)
    (fun w _ hw => hzero w hw)

private theorem vertex_ports_sum {M : Slot V → Slot V → ℝ}
    (hM : OddMatching.Atom M) (u : Slot V) (a : V)
    (hvertex : ∀ w, w ∉ outPorts a → M u w = 0) :
    (∑ b ∈ univ.erase a, M u (a, some b)) = 2 := by
  have hs := sum_eq_support (fun w => M u w) (outPorts a) hvertex
  have hi : (∑ w ∈ outPorts a, M u w) =
      ∑ b ∈ univ.erase a, M u (a, some b) := by
    unfold outPorts
    rw [Finset.sum_image]
    intro b _ c _ hbc
    simpa using hbc
  rw [hM.row, hi] at hs
  exact hs.symm

private theorem port_sum {M : Slot V → Slot V → ℝ}
    (hM : OddMatching.Atom M)
    (hport : ∀ a b, a ≠ b → ∀ w, w ∉ portMates a b →
      M (a, some b) w = 0)
    {a b : V} (hab : a ≠ b) :
    M (a, some b) (a, none) + M (a, some b) (a, some a) +
      M (a, some b) (b, some a) = 2 := by
  have hs := sum_eq_support (fun w => M (a, some b) w)
    (portMates a b) (hport a b hab)
  have hnone_self : ((a, none) : Slot V) ≠ (a, some a) := by simp
  have hnone_cross : ((a, none) : Slot V) ≠ (b, some a) := by simp
  have hself_cross : (a, some a) ≠ (b, some a) := by
    intro h
    exact hab (Prod.mk.inj h).1
  rw [hM.row] at hs
  simp [portMates, hnone_self, hnone_cross, hself_cross] at hs
  linarith

/-- The atom constraints give a zero-one two-factor. -/
theorem factor_twoFactor {M : Slot V → Slot V → ℝ}
    (hM : OddMatching.Atom M)
    (hvertexNone : ∀ a w, w ∉ outPorts a → M (a, none) w = 0)
    (hvertexSelf : ∀ a w, w ∉ outPorts a → M (a, some a) w = 0)
    (hport : ∀ a b, a ≠ b → ∀ w, w ∉ portMates a b →
      M (a, some b) w = 0) :
    TwoFactor (factor M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    by_cases hab : a = b
    · subst b
      rfl
    simp only [factor, if_neg hab, if_neg (Ne.symm hab)]
    rw [hM.symm]
  · intro a
    simp [factor]
  · intro a
    let N := univ.erase a
    have hnone := vertex_ports_sum hM (a, none) a (hvertexNone a)
    have hself := vertex_ports_sum hM (a, some a) a (hvertexSelf a)
    have hp (b : V) (hb : b ∈ N) :
        M (a, some b) (a, none) + M (a, some b) (a, some a) +
          M (a, some b) (b, some a) = 2 := by
      have hba : b ≠ a := Finset.ne_of_mem_erase (show b ∈ univ.erase a from hb)
      exact port_sum hM hport hba.symm
    have hsum := Finset.sum_congr rfl hp
    have hcross :
        (∑ b ∈ N, M (a, some b) (b, some a)) + 4 = 2 * N.card := by
      simp only [Finset.sum_add_distrib] at hsum
      have hnone' : (∑ b ∈ N, M (a, some b) (a, none)) = 2 := by
        simp_rw [hM.symm]
        exact hnone
      have hself' : (∑ b ∈ N, M (a, some b) (a, some a)) = 2 := by
        simp_rw [hM.symm]
        exact hself
      rw [hnone', hself'] at hsum
      norm_num at hsum ⊢
      linarith
    have hdiag : factor M a a = 0 := by simp [factor]
    rw [← Finset.sum_erase (s := univ) hdiag]
    change (∑ b ∈ N, factor M a b) = 2
    have hfactor (b : V) (hb : b ∈ N) :
        factor M a b = 1 - M (a, some b) (b, some a) / 2 := by
      have hba : b ≠ a := Finset.ne_of_mem_erase (show b ∈ univ.erase a from hb)
      simp [factor, hba.symm]
    rw [Finset.sum_congr rfl hfactor]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, one_mul]
    rw [← Finset.sum_div]
    linarith
  · intro a b
    by_cases hab : a = b
    · subst b
      exact Or.inl (by simp [factor])
    rcases hM.entries (a, some b) (b, some a) with hzero | htwo
    · exact Or.inr (by simp [factor, hab, hzero])
    · exact Or.inl (by simp [factor, hab, htwo])

#print axioms factor_twoFactor

end
end FactorGadget
