import JointRankLaw

/-!
# A height for each repair edge

A state is a set of obstructions. An edge removes a fixed subset.
Each family of states has a height between zero and the edge budget.
A repair order gives these heights for all families at once.
-/

namespace RailBridge.Height
open Finset
noncomputable section

open Classical

variable {Ω E I : Type}

/-- A successful repair removes every obstruction. -/
def Covers (C : E → Set Ω) (U : Set Ω) (F : Finset E) : Prop :=
  ∀ x ∈ U, ∃ e ∈ F, x ∈ C e

/-- States that remain in the family after the repair. -/
def back (K : Set Ω) (D : Set (Set Ω)) : Set (Set Ω) :=
  {U | U \ K ∈ D}

/-- Total mass in a family of states. -/
def mass [Fintype I] (p : I → ℝ) (S : I → Set Ω) (D : Set (Set Ω)) :=
  ∑ i, if S i ∈ D then p i else 0

variable [Fintype E] [Fintype I]

/-- The drop in edge heights must pay for each test in the collection. -/
def Certificate (C : E → Set Ω) (S : I → Set Ω) (p : I → ℝ) (b : E → ℝ)
    (Γ : Set (Set (Set Ω))) : Prop :=
  ∃ H : E → Set (Set Ω) → ℝ, (∀ e, Monotone (H e)) ∧
    (∀ e D, 0 ≤ H e D ∧ H e D ≤ b e) ∧
    ∀ D ∈ Γ, IsUpperSet D → (∅ : Set Ω) ∉ D →
      mass p S D ≤ ∑ e, (H e D - H e (back (C e) D))

theorem Certificate.restrict {C : E → Set Ω} {S : I → Set Ω} {p : I → ℝ} {b : E → ℝ}
    {Γ Δ : Set (Set (Set Ω))} (h : Certificate C S p b Γ) (hs : Δ ⊆ Γ) :
    Certificate C S p b Δ := by
  obtain ⟨H,hm,hb,ht⟩ := h
  exact ⟨H,hm,hb,fun D hd => ht D (hs hd)⟩

private def rest (C : E → Set Ω) (U : Set Ω) (F : Finset E) : Set Ω :=
  {x | x ∈ U ∧ ∀ e ∈ F, x ∉ C e}

variable [DecidableEq E]

omit [Fintype E] in
private theorem exits (C : E → Set Ω) (U : Set Ω) (F : Finset E) :
    ∃ P : E → Set Ω, ∀ D : Set (Set Ω), U ∈ D → rest C U F ∉ D →
      ∃ e ∈ F, P e ∈ D ∧ P e \ C e ∉ D := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => U, fun D hU hR => ?_⟩
    exact (hR (by simpa [rest] using hU)).elim
  | @insert e F he ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨fun k => if k = e then rest C U F else P k, fun D hU hR => ?_⟩
    by_cases h : rest C U F ∈ D
    · have heq : rest C U (insert e F) = rest C U F \ C e := by
        ext x
        simp [rest]
        tauto
      rw [heq] at hR
      exact ⟨e,mem_insert_self _ _,by simpa using And.intro h hR⟩
    obtain ⟨k,hk,ha,hb⟩ := hP D hU h
    have hne : k ≠ e := fun heq => he (heq ▸ hk)
    exact ⟨k,mem_insert_of_mem hk,by simpa [hne] using And.intro ha hb⟩

omit [Fintype E] in
private theorem before_exit {C : E → Set Ω} {U : Set Ω} {F : Finset E} (h : Covers C U F) :
    ∃ P : E → Set Ω, ∀ D : Set (Set Ω), U ∈ D → (∅ : Set Ω) ∉ D →
      ∃ e ∈ F, P e ∈ D ∧ P e \ C e ∉ D := by
  have hr : rest C U F = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false,iff_false]
    intro hx
    obtain ⟨e,he,hx'⟩ := h x hx.1
    exact hx.2 e he hx'
  simpa only [hr] using exits C U F

/-- Use the mass just before each edge as its height. The first exit pays for the row. -/
theorem of_covers {C : E → Set Ω} {S : I → Set Ω} {p : I → ℝ} {b : E → ℝ}
    {F : I → Finset E} (hp : ∀ i, 0 ≤ p i) (hc : ∀ i, Covers C (S i) (F i))
    (hb : ∀ e, Use p F e ≤ b e) :
    Certificate C S p b Set.univ := by
  choose P hP using fun i => before_exit (hc i)
  let q (i : I) (e : E) (D : Set (Set Ω)) :=
    if e ∈ F i ∧ P i e ∈ D then p i else 0
  have hq (i : I) (e : E) : Monotone (q i e) := by
    intro D A h
    unfold q
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact (h₂ ⟨h₁.1,h h₁.2⟩).elim
    · exact hp i
    · exact le_rfl
  refine ⟨fun e D => ∑ i, q i e D,fun e _ _ h => sum_le_sum fun i _ => hq i e h,?_,?_⟩
  · intro e D
    refine ⟨sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl,le_trans ?_ (hb e)⟩
    refine sum_le_sum fun i _ => ?_
    by_cases he : e ∈ F i
    · simp only [q,he,true_and,if_true]
      split <;> first | exact le_rfl | exact hp i
    · simp [q,he]
  intro D _ hd hz
  have hdrop (i : I) (e : E) (_ : e ∈ univ) : 0 ≤ q i e D - q i e (back (C e) D) := by
    exact sub_nonneg.mpr (hq i e (fun _ h => hd Set.diff_subset h))
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  split
  next h =>
    obtain ⟨e,he,hin,hout⟩ := hP i D h hz
    refine le_trans ?_ (single_le_sum (hdrop i) (mem_univ e))
    simp [q,back,he,hin,hout]
  next => exact sum_nonneg (hdrop i)

#print axioms of_covers

end
end RailBridge.Height
