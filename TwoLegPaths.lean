import LegAssignment
import LegEnds
import LegCuts

/-!
# Two paths in a half-integral leg

A row of the upper triangle gives the weight on steps from one vertex.
Select a permutation that ends at the first contact. Each step consumes
one copy. The other copies give a second permutation.
-/

namespace TightChain
open Finset FractionalCuts

noncomputable section
variable {W : Type} [Fintype W] [LinearOrder W] [OrderTop W] [OrderBot W]

private def legUse (σ : Equiv.Perm (Option W)) (u v : W) : ℝ :=
  if u ≠ ⊤ ∧ (σ (some u)).getD ⊤ = v then 1 else 0

omit [OrderBot W] in
private lemma legUse_row (σ : Equiv.Perm (Option W)) (u : W) (hu : u ≠ ⊤) :
    ∑ v, legUse σ u v = 1 := by simp [legUse,hu]

omit [OrderBot W] in
private lemma legUse_column (σ : Equiv.Perm (Option W)) (v : W) :
    (if (σ none).getD ⊤ = v then (1:ℝ) else 0) +
      (if (σ (some ⊤)).getD ⊤ = v then 1 else 0) + (∑ u, legUse σ u v) =
      if v = ⊤ then 2 else 1 := by
  let h (a : Option W) : ℝ := if a.getD ⊤ = v then 1 else 0
  have hc := Equiv.sum_comp σ h
  rw [Fintype.sum_option, Fintype.sum_option,
    ← add_sum_erase univ (fun i => h (σ (some i))) (mem_univ (⊤ : W))] at hc
  have ht : (∑ u, legUse σ u v) = ∑ u ∈ univ.erase ⊤, h (σ (some u)) := by
    rw [← add_sum_erase _ (fun u => legUse σ u v) (mem_univ (⊤ : W)),
      show legUse σ ⊤ v = 0 by simp [legUse],zero_add]
    exact sum_congr rfl fun u hu => by simp [legUse,h,(mem_erase.mp hu).1]
  rw [ht,add_assoc]
  change h (σ none) + _ = _
  rw [hc]
  by_cases hv : v = ⊤ <;> norm_num [h,hv,eq_comm]

private theorem leg_step_exists (r : W → ℝ) (x : W → W → ℝ)
    (hr : ∀ v, 0 ≤ r v) (hx : ∀ u v, 0 ≤ x u v)
    (hr1 : ∑ v, r v = 1)
    (hout : ∀ u : W, u ≠ ⊤ → (∑ v, if u < v then x u v else 0) = 1)
    (hin : ∀ v : W, (if ⊥ = v then (1:ℝ) else 0) + r v +
      (∑ u, if u < v then x u v else 0) = if v = ⊤ then 2 else 1)
    (w : W) (hw : 0 < r w) (d : ℝ) (hd : 0 < d)
    (hi : ∀ u v, ∃ n : ℤ, d * x u v = n) :
    ∃ σ : Equiv.Perm (Option W), (σ none).getD ⊤ = ⊥ ∧ (σ (some ⊤)).getD ⊤ = w ∧
      (∀ u, u ≠ ⊤ → u < (σ (some u)).getD ⊤) ∧
      ∀ u v, legUse σ u v ≤ d * (if u < v then x u v else 0) := by
  let l (v : W) : ℝ := if ⊥ = v then 1 else 0
  obtain ⟨μ,hμ,_,hinc,hl,hr',hed⟩ := leg_assignment l r x
    (fun v => by unfold l; split <;> norm_num) hr hx (by simp [l]) hr1 hout hin
  rw [← hr' w] at hw
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero hw.ne'
  split at hσ
  case isFalse => contradiction
  rename_i hright
  have hpos := lt_of_le_of_ne (hμ σ) (Ne.symm hσ)
  have hm (u : Option W) :
      0 < ∑ τ, if (τ u).getD ⊤ = (σ u).getD ⊤ then μ τ else 0 := by
    exact lt_of_lt_of_le (by simpa using hpos)
      (single_le_sum (f := fun τ => if (τ u).getD ⊤ = (σ u).getD ⊤ then μ τ else 0)
        (fun τ _ => by dsimp; split <;> [exact hμ _; exact le_rfl]) (mem_univ σ))
  refine ⟨σ,?_,hright,hinc σ hpos,?_⟩
  · have h := hm none
    rw [hl] at h
    unfold l at h
    split at h
    · exact Eq.symm ‹_›
    · exact absurd h (lt_irrefl _)
  · intro u v
    unfold legUse
    split
    · rename_i h
      rcases h with ⟨hu,rfl⟩
      have h := hm (some u)
      rw [hed _ _ hu, if_pos (hinc σ hpos u hu)] at h
      rw [if_pos (hinc σ hpos u hu)]
      obtain ⟨n,hn⟩ := hi u ((σ (some u)).getD ⊤)
      have hp := mul_pos hd h
      rw [hn] at hp ⊢
      have hn' : (0:ℤ) < n := by exact_mod_cast hp
      exact_mod_cast (show (1:ℤ) ≤ n by omega)
    · exact mul_nonneg hd.le (by split <;> [exact hx _ _; exact le_rfl])

private theorem leg_two_perms (t : Bool → W) (x : W → W → ℝ)
    (hx : ∀ u v, 0 ≤ x u v) (hi : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    (hout : ∀ u : W, u ≠ ⊤ → (∑ v, if u < v then x u v else 0) = 1)
    (hin : ∀ v : W, (if ⊥ = v then (1:ℝ) else 0) +
      ((if t false = v then 1 else 0) + (if t true = v then 1 else 0))/2 +
      (∑ u, if u < v then x u v else 0) = if v = ⊤ then 2 else 1) :
    ∃ σ : Bool → Equiv.Perm (Option W),
      (∀ b, (σ b none).getD ⊤ = ⊥ ∧ (σ b (some ⊤)).getD ⊤ = t b ∧
        ∀ u, u ≠ ⊤ → u < (σ b (some u)).getD ⊤) ∧
      ∀ u v, (∑ b, legUse (σ b) u v) = 2 * (if u < v then x u v else 0) := by
  let r (v : W) : ℝ := ((if t false = v then 1 else 0) + (if t true = v then 1 else 0))/2
  have hr (v) : 0 ≤ r v := by dsimp [r]; split_ifs <;> norm_num
  have hr1 : (∑ v, r v) = 1 := by
    dsimp [r]
    rw [← sum_div, sum_add_distrib]
    norm_num
  obtain ⟨σ,hσ,hσ',hinc,hle⟩ := leg_step_exists r x hr hx hr1 hout hin
    (t false) (by by_cases h : t true = t false <;> norm_num [r,h]) 2 (by norm_num) (by
      intro u v
      obtain ⟨n,hn⟩ := hi u v
      exact ⟨n, by simpa using hn⟩)
  let y (u v : W) := 2 * (if u < v then x u v else 0) - legUse σ u v
  have hy (u v) : 0 ≤ y u v := sub_nonneg.mpr (hle u v)
  have hy' (u v) : (if u < v then y u v else 0) = y u v := by
    split
    · rfl
    rename_i huv
    apply le_antisymm (hy u v)
    have he : 0 ≤ legUse σ u v := by unfold legUse; split <;> norm_num
    simpa [y,huv] using he
  have hyo (u) (hu : u ≠ (⊤ : W)) : ∑ v, (if u < v then y u v else 0) = 1 := by
    simp only [hy']
    dsimp [y]
    rw [sum_sub_distrib,← mul_sum,hout u hu,legUse_row σ u hu]
    norm_num
  let s (v : W) : ℝ := if t true = v then 1 else 0
  have hyi (v : W) : (if ⊥ = v then (1:ℝ) else 0) + s v +
      (∑ u, if u < v then y u v else 0) = if v = ⊤ then 2 else 1 := by
    have h := legUse_column σ v
    rw [hσ,hσ'] at h
    simp only [hy',y,sum_sub_distrib,← mul_sum,s]
    linarith [hin v]
  have hyd (u v) : ∃ n : ℤ, 1 * y u v = n := by
    obtain ⟨n,hn⟩ := hi u v
    simp only [one_mul, y,legUse]
    split_ifs
    · exact ⟨(n:ℤ)-1, by push_cast; rw [hn]⟩
    · exact ⟨n, by simp [hn]⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  obtain ⟨τ,hτ,hτ',hinc',hle'⟩ := leg_step_exists s y
    (by intro v; dsimp [s]; split <;> norm_num) hy (by simp [s]) hyo hyi
    (t true) (by simp [s]) 1 (by norm_num) hyd
  refine ⟨fun b => if b then τ else σ,?_,?_⟩
  · rintro (_|_)
    · exact ⟨hσ,hσ',hinc⟩
    · exact ⟨hτ,hτ',hinc'⟩
  intro u v
  rw [Fintype.sum_bool]
  by_cases hu : u = ⊤
  · simp [hu,legUse]
  have he := (sum_eq_sum_iff_of_le (s := univ) (fun w _ => hle' u w)).mp
    (by simp only [one_mul,legUse_row τ u hu,hyo u hu]) v (mem_univ _)
  rw [one_mul,hy'] at he
  change legUse τ u v + legUse σ u v = _
  rw [he,sub_add_cancel]

omit [OrderBot W] in
private theorem legUse_sum (σ : Equiv.Perm (Option W)) (c : W → W → ℝ) :
    (∑ u : {u : W // u ≠ ⊤}, c u (legStep σ u)) =
    ∑ u, ∑ v, c u v * legUse σ u v := by
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun u => ∑ v, c u v * legUse σ u v) ⊤]
  simp only [show ∀ v, legUse σ ⊤ v = 0 from fun v => by simp [legUse],
    mul_zero,sum_const_zero,zero_add]
  exact sum_congr rfl fun u _ => by simp [legUse,legStep,u.property]

omit [OrderBot W] in
private theorem legUse_cost (σ : Bool → Equiv.Perm (Option W)) (x : W → W → ℝ)
    (hs : ∀ u v, x u v = x v u) (hz : ∀ u, x u u = 0)
    (he : ∀ u v, (∑ b, legUse (σ b) u v) = 2 * (if u < v then x u v else 0))
    (c : W → W → ℝ) (hc : ∀ u v, c u v = c v u) :
    (∑ b, ∑ u : {u : W // u ≠ ⊤}, c u (legStep (σ b) u)) =
      ∑ u, ∑ v, c u v * x u v := by
  let w (u v : W) := c u v * (if u < v then x u v else 0)
  have h (u v : W) : c u v * x u v = w u v + w v u := by
    rcases lt_trichotomy u v with h|h|h
    · simp [w,h,not_lt.mpr h.le]
    · subst v; simp [w,hz]
    · simp [w,h,not_lt.mpr h.le,hc v u,hs v u]
  simp_rw [legUse_sum]
  calc
    _ = ∑ u, ∑ v, 2 * w u v := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [← mul_sum,he]; dsimp only [w]; ring
    _ = _ := by
      simp_rw [h,sum_add_distrib,← mul_sum]
      rw [sum_comm (f := fun u v => w v u),two_mul]

/-- The two paths partition the internal copies. Each path starts at the bottom.
The paths can end at the same city. -/
theorem two_leg_paths {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hi : ∀ u v, ∃ n : ℕ, 2 * x u v = n)
    (p : W → V) (hp : Function.Injective p)
    (ht : ∀ w, cutWeight x ((univ.filter fun t => w ≤ t).image p) = 2)
    (t : Bool → W)
    (hext : ∀ v : W, (if ⊥ = v then (1:ℝ) else 0) +
      ((if t false = v then 1 else 0) + (if t true = v then 1 else 0))/2 +
      (∑ u, x (p v) (p u)) = 2) :
    ∃ P : Bool → {u : W // u ≠ ⊤} → W × W,
      (∀ b e, (P b e).1 ≠ (P b e).2) ∧
      (∀ b, ∀ h : W → Bool, (∀ e, h (P b e).1 = h (P b e).2) → ∀ u v, h u = h v) ∧
      (∀ b, ∀ z : W → ZMod 2, (∑ e, (z (P b e).1 + z (P b e).2)) = z ⊥ + z (t b)) ∧
      ∀ c : W → W → ℝ, (∀ u v, c u v = c v u) →
        (∑ b, ∑ e, c (P b e).1 (P b e).2) = ∑ u, ∑ v, c u v * x (p u) (p v) := by
  have hl := leg_incoming hx p hp ht (fun v => if ⊥ = v then (1:ℝ) else 0)
    (fun v => ((if t false = v then 1 else 0) + (if t true = v then 1 else 0))/2) hext
  obtain ⟨σ,hσ,huse⟩ := leg_two_perms t (fun u v => x (p u) (p v))
    (fun _ _ => hx.nonneg _ _) (fun _ _ => hi _ _) (leg_outgoing hx p hp ht) hl
  refine ⟨fun b e => (e.val,legStep (σ b) e),?_,?_,?_,legUse_cost σ _
    (fun _ _ => hx.symm _ _) (fun _ => hx.diag_zero _) huse⟩
  · intro b e
    simpa [legStep,e.property] using ((hσ b).2.2 e e.property).ne
  · intro b h he
    refine leg_connected (σ b) (hσ b).2.2 h ?_
    intro u
    by_cases hu : u = ⊤
    · simp [hu,legStep]
    exact he ⟨u,hu⟩
  · intro b z
    have hz := leg_parity (σ b) z
    rw [Fintype.sum_eq_add_sum_subtype_ne _ ⊤,(hσ b).1,(hσ b).2.1] at hz
    rw [show legStep (σ b) ⊤ = ⊤ by simp [legStep],CharTwo.add_self_eq_zero,zero_add] at hz
    exact hz

#print axioms two_leg_paths
end
end TightChain
