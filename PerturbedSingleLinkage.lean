import SelectedCutCertificate

namespace PerturbedSingleLinkage
variable {V : Type*}

inductive Reach (c : V → V → ℝ) (s : ℝ) : V → V → Prop
  | refl (a) : Reach c s a a
  | step {a b z} : Reach c s a b → c b z ≤ s → Reach c s a z

theorem component (c : V → V → ℝ) (C : Set V) (a : V) (ha : a ∈ C) (s : ℝ)
    (hin : ∀ b ∈ C, c a b ≤ s)
    (hout : ∀ b ∈ C, ∀ z ∉ C, s < c b z) :
    ∀ b, Reach c s a b ↔ b ∈ C := by
  intro b
  constructor
  · intro h
    induction h with
    | refl => exact ha
    | step _ hcost ih =>
      by_contra hn
      exact (not_lt_of_ge hcost) (hout _ ih _ hn)
  · intro hb
    exact Reach.step (Reach.refl a) (hin b hb)

/-- A planted cluster is exactly a threshold component at every admissible
height, without any metric assumption on the observed cost table. -/
theorem planted (u c : V → V → ℝ) (C : Set V) (a : V) (ha : a ∈ C)
    (h k η s : ℝ) (hl : h+η ≤ s) (hu : s < k)
    (herr : ∀ i j, u i j ≤ c i j ∧ c i j ≤ u i j+η)
    (hin : ∀ b ∈ C, u a b ≤ h)
    (hout : ∀ b ∈ C, ∀ z ∉ C, k ≤ u b z) :
    ∀ b, Reach c s a b ↔ b ∈ C := by
  apply component c C a ha s
  · intro b hb
    linarith [(herr a b).2, hin b hb]
  · intro b hb z hz
    linarith [(herr b z).1, hout b hb z hz]

def heights (c : V → V → ℝ) (a b : V) : Set ℝ :=
  {s | 0 ≤ s ∧ Reach c s a b}

noncomputable def bottleneck (c : V → V → ℝ) (a b : V) : ℝ :=
  sInf (heights c a b)

/-- One-sided stability of subdominant bottlenecks, including diagonal pairs. -/
theorem bottleneck_bounds (u c : V → V → ℝ) (η : ℝ)
    (hzero : ∀ a, u a a = 0) (hn : ∀ a b, 0 ≤ u a b)
    (htri : ∀ a b z, u a z ≤ max (u a b) (u b z))
    (herr : ∀ i j, u i j ≤ c i j ∧ c i j ≤ u i j+η)
    (a b : V) :
    u a b ≤ bottleneck c a b ∧ bottleneck c a b ≤ c a b ∧
      0 ≤ c a b-bottleneck c a b ∧ c a b-bottleneck c a b ≤ η := by
  have hc : c a b ∈ heights c a b :=
    ⟨(hn a b).trans (herr a b).1, Reach.step (Reach.refl a) le_rfl⟩
  have hbdd : BddBelow (heights c a b) := ⟨0, fun _ h => h.1⟩
  have lower : u a b ≤ bottleneck c a b := by
    apply le_csInf ⟨_, hc⟩
    intro s hs
    obtain ⟨hs,hpath⟩ := hs
    clear hc hbdd
    induction hpath with
    | refl => simpa only [hzero] using hs
    | step _ hz ih => exact (htri _ _ _).trans (max_le ih ((herr _ _).1.trans hz))
  have upper : bottleneck c a b ≤ c a b := csInf_le hbdd hc
  exact ⟨lower,upper,by linarith,by linarith [(herr a b).2]⟩

#print axioms component
#print axioms planted
#print axioms bottleneck_bounds
end PerturbedSingleLinkage
