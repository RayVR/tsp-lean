import ThreeMarks

/-!
# A second vertex with all three splits

Count the edges common to two even sets modulo two.
A split of each of the three types at the root gives odd parity there.
A second vertex has odd parity and sees the two colors in each sample.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {e : Fin 4 → E} {x : Fin 3 → E → Bool}

omit [DecidableEq E] in
private theorem other_star (f : E → ZMod 2) (h : (∑ d ∈ star g none, f d) ≠ 0) :
    ∃ a : V, (∑ d ∈ star g (some a), f d) ≠ 0 := by
  have hz : (∑ v, ∑ d ∈ star g v, f d) = 0 := by
    simp only [star, sum_filter]
    rw [sum_comm]
    refine sum_eq_zero fun d _ => ?_
    rw [← edge_sum_star (g := g) (f := fun _ => f d)]
    exact (show ∀ u : ZMod 2, u + u = 0 by decide) _
  by_contra! hn
  rw [Fintype.sum_option, sum_eq_zero (fun a _ => hn a), add_zero] at hz
  exact h hz

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem mono_even {S : Finset E} {y z : E → Bool}
    (hy : Even (∑ d ∈ S, (y d).toNat)) (hz : Even (∑ d ∈ S, (z d).toNat))
    (h : (∑ d ∈ S, ((y d && z d).toNat : ZMod 2)) ≠ 0) :
    (∀ b, ∃ d ∈ S, y d = b) ∧ (∀ b, ∃ d ∈ S, z d = b) ∧
      (∀ b, ∃ d ∈ S, (y d ^^ z d) = b) := by
  have zero (w : E → Bool) (hw : Even (∑ d ∈ S, (w d).toNat)) :
      (∑ d ∈ S, ((w d).toNat : ZMod 2)) = 0 := by
    obtain ⟨k,hk⟩ := hw
    rw [← Nat.cast_sum,hk,Nat.cast_add]
    exact (show ∀ u : ZMod 2, u + u = 0 by decide) _
  have h0 : (∑ d ∈ S, ((false.toNat : ℕ) : ZMod 2)) = 0 := by simp
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_⟩ <;> by_contra! hn <;> apply h
  · cases b
    · refine Eq.trans (sum_congr rfl fun d hd => ?_) (zero z hz)
      have := hn d hd
      simp [Bool.eq_true_of_not_eq_false this]
    · refine Eq.trans (sum_congr rfl fun d hd => ?_) h0
      have := hn d hd
      simp [Bool.eq_false_of_not_eq_true this]
  · cases b
    · refine Eq.trans (sum_congr rfl fun d hd => ?_) (zero y hy)
      have := hn d hd
      simp [Bool.eq_true_of_not_eq_false this]
    · refine Eq.trans (sum_congr rfl fun d hd => ?_) h0
      have := hn d hd
      simp [Bool.eq_false_of_not_eq_true this]
  · cases b
    · refine Eq.trans (sum_congr rfl fun d hd => ?_) h0
      have he := (show ∀ u v : Bool, (u ^^ v) ≠ false → (u && v) = false by decide) _ _ (hn d hd)
      rw [he]
    · refine Eq.trans (sum_congr rfl fun d hd => ?_) (zero y hy)
      have he := (show ∀ u v : Bool, (u ^^ v) ≠ true → (u && v) = u by decide) _ _ (hn d hd)
      rw [he]

theorem split_anchor (he : Ports g e) (h₀ : Parity g (x 0)) (h₁ : Parity g (x 1))
    (hx : ∀ d, x 2 d = (x 0 d ^^ x 1 d))
    (hs : cutState (x 0 ∘ e) = 1) (ht : cutState (x 1 ∘ e) = 2) :
    ∃ a : V, ∀ i c, ∃ d ∈ star g (some a), x i d = c := by
  obtain ⟨u,hu⟩ := state_flip (pattern 1) (x 0 ∘ e) (pattern_even _) (he.even h₀)
    ((pattern_state _).trans hs.symm)
  obtain ⟨v,hv⟩ := state_flip (pattern 2) (x 1 ∘ e) (pattern_even _) (he.even h₁)
    ((pattern_state _).trans ht.symm)
  have h : (∑ d ∈ star g none, ((x 0 d && x 1 d).toNat : ZMod 2)) ≠ 0 := by
    rw [← he.2,sum_image he.1.injOn]
    change (∑ i, (((x 0 ∘ e) i && (x 1 ∘ e) i).toNat : ZMod 2)) ≠ 0
    simp_rw [← hu,← hv]
    exact (show ∀ u v : Bool, (∑ i : Fin 4,
      (((pattern 1 i ^^ u) && (pattern 2 i ^^ v)).toNat : ZMod 2)) ≠ 0 by
        simp only [Fin.sum_univ_four]
        unfold pattern
        decide) u v
  obtain ⟨a,ha⟩ := other_star (g := g) (fun d => ((x 0 d && x 1 d).toNat : ZMod 2)) h
  obtain ⟨h₁',h₂',h₃'⟩ := mono_even (h₀ (some a)) (h₁ (some a)) ha
  refine ⟨a,fun i c => ?_⟩
  fin_cases i
  · exact h₁' c
  · exact h₂' c
  · obtain ⟨d,hd,heq⟩ := h₃' c
    exact ⟨d,hd,(hx d).trans heq⟩

#print axioms split_anchor
end
end RailBridge.Paired
