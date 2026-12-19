import CubicThird
import CubicPartition

/-!
# A weighted walk bound on a cubic graph

Each perfect matching has a charge budget of k.
Test cuts of size four or more that contain only matching edges.

The cycles and a doubled connection give a cost ratio of (2k+4)/(3k).
-/

namespace Hexagon

open Finset RailBridge

variable {V E : Type} [Fintype V] [Fintype E] (w : Wiring V E)

/-- The sum of the vertex charges on a shore covers its cut deficit. -/
def Wiring.charges [DecidableEq E] (k : ℕ) : Prop :=
  ∀ P : Finset E, (∀ v, ∃! i, w.edge v i ∈ P) →
    ∃ a : V → ℕ, (∑ v, a v) ≤ k ∧
      ∀ f : V → Bool, (∀ e ∉ P, f (w.ends e).1 = f (w.ends e).2) →
        4 ≤ boundary w.ends f →
        k ≤ boundary w.ends f + ∑ v ∈ univ.filter (fun x => f x = true), a v

theorem Wiring.charges_four [DecidableEq E] : w.charges 4 := by
  intro P _
  exact ⟨fun _ => 0, by simp, fun _ _ h => h.trans (Nat.le_add_right _ _)⟩

private theorem connection_ratio (k : ℕ) (hk : 4 ≤ k) (s p t : ℝ)
    (hp : s ≤ 3 * p) (ht : (k : ℝ) * t ≤ 2 * p) :
    s - p + 2*t ≤ (2*(k : ℝ)+4)/(3*k)*s := by
  have h4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : (0:ℝ) < 3*k)]
  nlinarith only [ht,mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr hp)]

/-- Keep the chosen cycles. The repair uses two copies of each edge of the connection. -/
theorem Wiring.repair_matching [DecidableEq V] [Nonempty V] [DecidableEq E]
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    {k : ℕ} (hk : 4 ≤ k) (hb : w.charges k)
    {J : Type} [Fintype J] [Nonempty J] (F : J → Finset E)
    (hp : ∀ j v, ∃! i, w.edge v i ∈ F j)
    (hf : ∀ e, 3 * (univ.filter fun j => e ∈ F j).card = Fintype.card J)
    (j : J) (c : E → ℝ) (hn : ∀ e, 0 ≤ c e) :
    ∃ m : E → ℕ, Walk w m ∧ (∀ e, m e = 1 ↔ e ∉ F j) ∧
      (∑ e, (m e : ℝ) * c e) ≤ (∑ e, c e) - (∑ e ∈ F j, c e) +
        2 * (2 / (k : ℝ) * ∑ e ∈ F j, c e) := by
  obtain ⟨a,ha,ha'⟩ := hb (F j) (hp j)
  have hcon : Connected w.ends univ := by
    intro f h u v
    by_contra hne
    have h3 := hc f ⟨u,v,hne⟩
    simp [boundary,jump,fun e => h e (mem_univ _)] at h3
  obtain ⟨T,ht,hcost⟩ := connect_cycles w (F j) k (by omega) hcon a ha (by
    intro f hne h
    refine ha' f h ?_
    have h3 := hc f hne
    by_contra! hn'
    obtain ⟨_,e,he,hd⟩ := tight_matching w F hp hf f (by omega) j
    exact hd (h e he)) c hn
  obtain ⟨m,hm,hs,hcost'⟩ := repaired w (F j) T (hp j) ht c hn
  have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hle : (∑ e ∈ T, c e) ≤ 2 / (k : ℝ) * ∑ e ∈ F j, c e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
    exact hcost
  exact ⟨m, hm, hs, hcost'.trans (by gcongr)⟩

theorem Wiring.charged_walk [DecidableEq V] [Nonempty V] [DecidableEq E]
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    {k : ℕ} (hk : 4 ≤ k) (hb : w.charges k) (c : E → ℝ) (hn : ∀ e, 0 ≤ c e) :
    ∃ m : E → ℕ, Walk w m ∧ (∀ v, pair (m ∘ w.edge v) ≠ none) ∧
      (∑ e, (m e : ℝ) * c e) ≤ (2*(k : ℝ)+4)/(3*k) * ∑ e, c e := by
  obtain ⟨J,_,_,F,hp,hf⟩ := matching_law w hc
  obtain ⟨j,hj⟩ := expensive_matching F hf c
  obtain ⟨m,hm,hs,hcost⟩ := w.repair_matching hc hk hb F hp hf j c hn
  refine ⟨m,hm,?_,hcost.trans (connection_ratio k hk _ _ _ hj ?_)⟩
  · intro v hnone
    obtain ⟨i, _, huniq⟩ := hp j v
    have hne : i + 1 ≠ i := by fin_cases i <;> decide
    have hnot : w.edge v (i + 1) ∉ F j := fun hmem => hne (huniq _ hmem)
    exact (pair_spec (m ∘ w.edge v) (fun s => hm.bound (w.edge v s)) (hm.even v)).1
      hnone (i + 1) ((hs _).mpr hnot)
  · have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne']

#print axioms Wiring.repair_matching
#print axioms Wiring.charged_walk

end Hexagon
