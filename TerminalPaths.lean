import TerminalRank

/-!
# The exact test on the remaining vertices

Suppose isolation uses the full allowance. In each other state of positive weight, the vertex must have a path to a terminal.
Use the rank bound on the terminals and that vertex.
-/

namespace RailBridge
open Finset
open scoped Classical
noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {t : ℝ} {T : Finset V}
  {A : I → Finset V}

theorem RankBound.missing (hr : RankBound g S p t) (hT : T.Nonempty) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, ∀ e ∈ S i, (g e).1 ≠ (g e).2 → (g e).1 ∉ A i ∧ (g e).2 ∉ A i)
    (hs : ∀ v ∉ T, t ≤ ∑ i, if v ∈ A i then p i else 0) (v : V) (hv : v ∉ T) :
    (∑ i, if ∃ z : V → Bool,
        (∀ e ∈ S i, z (g e).1 = z (g e).2) ∧ ∀ u ∈ T, z v ≠ z u
        then p i else 0) ≤ t := by
  let Q (i : I) := ∃ z : V → Bool,
    (∀ e ∈ S i, z (g e).1 = z (g e).2) ∧ ∀ u ∈ T, z v ≠ z u
  have hex (i) : ∃ f : V → Bool,
      (∀ e ∈ S i, f (g e).1 = f (g e).2) ∧ (∀ u ∈ T, f u = false) ∧ (Q i → f v = true) := by
    by_cases h : Q i
    · obtain ⟨z,hz,hn⟩ := h
      refine ⟨fun u => decide (z v = z u),fun e he => ?_,fun u hu => ?_,fun _ => by simp⟩
      · simp only [hz e he]
      · simp [hn u hu]
    · exact ⟨fun _ => false,fun _ _ => rfl,fun _ _ => rfl,fun h' => (h h').elim⟩
  choose f hf hz hb using hex
  let h : V → Bool := fun u => decide (u = v)
  have ho (u) (hu : u ∈ T) : h u = false := by
    have hn : u ≠ v := fun e => hv (e ▸ hu)
    simp [h,hn]
  have hv' : h v = true := by simp [h]
  have hsub : ∀ i, ∀ u ∈ insert v T, ∀ w ∈ insert v T, h u = h w → f i u = f i w := by
    intro i u hu w hw he
    rcases mem_insert.mp hu with hu'|hu' <;> rcases mem_insert.mp hw with hw'|hw'
    · rw [hu',hw']
    · simp [hu',hv',ho _ hw'] at he
    · simp [hw',hv',ho _ hu'] at he
    · rw [hz i _ hu',hz i _ hw']
  have ht := hr.restrict (insert_nonempty v T) hp ha
    (fun u hu => hs u (fun hm => hu (mem_insert_of_mem hm))) h f hf hsub
  obtain ⟨a,ha'⟩ := hT
  have hfull (w : V → Bool) (h₀ : w a = false) (h₁ : w v = true) :
      (insert v T).image w = univ := by
    refine eq_univ_of_forall fun b => ?_
    cases b
    · exact mem_image.mpr ⟨a,mem_insert_of_mem ha',h₀⟩
    · exact mem_image.mpr ⟨v,mem_insert_self _ _,h₁⟩
  rw [hfull h (ho a ha') hv',card_univ,Fintype.card_bool] at ht
  rw [show (((2-1:ℕ) : ℝ) * t) = t by norm_num] at ht
  refine le_trans ?_ ht
  refine sum_le_sum fun i _ => ?_
  split
  · next hq =>
      rw [hfull (f i) (hz i a ha') (hb i hq),card_univ,Fintype.card_bool]
      norm_num
  · exact mul_nonneg (hp i) (Nat.cast_nonneg _)

/-- For a set of terminals, the rank and the individual tests are exact at the isolation limit. -/
theorem rank_iff_terminals (hT : T.Nonempty) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, ∀ e ∈ S i, (g e).1 ≠ (g e).2 → (g e).1 ∉ A i ∧ (g e).2 ∉ A i)
    (hs : ∀ v ∉ T, t ≤ ∑ i, if v ∈ A i then p i else 0) :
    RankBound g S p t ↔
      (∀ v ∉ T, (∑ i, if ∃ z : V → Bool,
        (∀ e ∈ S i, z (g e).1 = z (g e).2) ∧ ∀ u ∈ T, z v ≠ z u
          then p i else 0) ≤ t) ∧
      (∀ {α : Type} [DecidableEq α] (h : V → α) (f : I → V → α),
        (∀ i, ∀ e ∈ S i, f i (g e).1 = f i (g e).2) →
        (∀ i, ∀ u ∈ T, ∀ v ∈ T, h u = h v → f i u = f i v) →
        (∑ i, p i * (((T.image (f i)).card - 1 : ℕ) : ℝ)) ≤
          (((T.image h).card - 1 : ℕ) : ℝ) * t) := by
  letI : Nonempty V := ⟨hT.choose⟩
  exact ⟨fun hr => ⟨hr.missing hT hp ha hs,fun h f => hr.restrict hT hp ha hs h f⟩,
    fun h => rank_from_terminals hT hp h.1 (fun u f => h.2 u f)⟩

#print axioms RankBound.missing
#print axioms rank_iff_terminals
end
end RailBridge

/-!
# All active components must contain a terminal

An isolated nonterminal uses its full allowance.
A missed path in a different state of positive weight would cost more than the allowance.
-/

namespace RailBridge
open Finset
open scoped Classical
noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {t : ℝ} {T : Finset V}
  {A : I → Finset V}

theorem rank_iff_paths (hT : T.Nonempty) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, ∀ e ∈ S i, (g e).1 ≠ (g e).2 → (g e).1 ∉ A i ∧ (g e).2 ∉ A i)
    (hs : ∀ v ∉ T, (∑ i, if v ∈ A i then p i else 0) = t) :
    RankBound g S p t ↔
      (∀ i, 0 < p i → ∀ v ∉ T, v ∉ A i → ∀ z : V → Bool,
        (∀ e ∈ S i, z (g e).1 = z (g e).2) → ∃ u ∈ T, z v = z u) ∧
      (∀ {α : Type} [DecidableEq α] (h : V → α) (f : I → V → α),
        (∀ i, ∀ e ∈ S i, f i (g e).1 = f i (g e).2) →
        (∀ i, ∀ u ∈ T, ∀ v ∈ T, h u = h v → f i u = f i v) →
        (∑ i, p i * (((T.image (f i)).card - 1 : ℕ) : ℝ)) ≤
          (((T.image h).card - 1 : ℕ) : ℝ) * t) := by
  rw [rank_iff_terminals hT hp ha (fun v hv => (hs v hv).ge)]
  apply and_congr_left'
  constructor
  · intro h i hi v hv hn z hz
    by_contra! hno
    refine (not_lt_of_ge ((h v hv).trans (hs v hv).ge)) (sum_lt_sum ?_ ?_)
    · intro j _
      by_cases hmem : v ∈ A j
      · have he : ∃ y : V → Bool, (∀ e ∈ S j, y (g e).1 = y (g e).2) ∧
            ∀ u ∈ T, y v ≠ y u := by
          refine ⟨fun w => decide (w = v),?_,?_⟩
          · intro e he
            by_cases hne : (g e).1 = (g e).2
            · simp [hne]
            obtain ⟨hl,hr⟩ := ha j e he hne
            have hl' : (g e).1 ≠ v := fun h' => hl (h'.symm ▸ hmem)
            have hr' : (g e).2 ≠ v := fun h' => hr (h'.symm ▸ hmem)
            simp [hl',hr']
          · intro u hu
            have hne : u ≠ v := fun he => hv (he ▸ hu)
            simp [hne]
        rw [if_pos hmem,if_pos he]
      · rw [if_neg hmem]
        split
        · exact hp j
        · exact le_rfl
    · refine ⟨i,mem_univ _,?_⟩
      rw [if_neg hn,if_pos (show ∃ y : V → Bool, (∀ e ∈ S i, y (g e).1 = y (g e).2) ∧
        ∀ u ∈ T, y v ≠ y u from ⟨z,hz,hno⟩)]
      exact hi
  · intro h v hv
    refine le_trans ?_ (hs v hv).le
    refine sum_le_sum fun i _ => ?_
    by_cases hm : v ∈ A i
    · rw [if_pos hm]
      split
      · exact le_rfl
      · exact hp i
    rw [if_neg hm]
    split
    · next he =>
        obtain ⟨z,hz,hn⟩ := he
        apply le_of_not_gt
        intro hpos
        obtain ⟨w,hw,heq⟩ := h i hpos v hv hm z hz
        exact hn w hw heq
    · exact le_rfl

#print axioms rank_iff_paths
end
end RailBridge
