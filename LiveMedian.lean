import TwoLive

/-!
# A marked pair at the vertex to delete

A marked pair agrees with probability one third. If that agreement forces
the full star to have one color, the other two splits share the rest of the mass.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → Option V × Option V} {e : Fin 4 → E} {x : I → E → Bool} {p : I → ℝ}

theorem marked_absence (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {v : V} {a b : E} (ha : a ∈ star g (some v)) (hb : b ∈ star g (some v))
    (hs : sep p x a b = 2/3) :
    (∑ t : I × Bool, if ∀ d ∈ star g (some v), x t.1 d ≠ t.2
      then p t.1 else 0) ≤ 1/3 := by
  rw [missing_color_sum v ha]
  have h : (∑ i, if ∀ d ∈ star g (some v), x i d = x i a then p i else 0) +
      sep p x a b ≤ ∑ i, p i := by
    unfold sep rate
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split
    · next h => simp [diff,h b hb]
    · unfold diff
      split <;> simp [hp i]
  linarith

theorem marked_root (he : Ports g e) (ht : ∑ i, p i = 1)
    {k : Fin 3} (hd : sep p x (e 0) (e k.succ) = 2/3)
    (hm : ∀ i, x i (e 0) = x i (e k.succ) → ∀ d ∈ star g none, x i d = x i (e 0)) :
    (∑ t : I × Bool, if ∀ j, x t.1 (e j) = t.2 then p t.1 else 0) ≤ 1/3 := by
  have ha : (∑ t : I × Bool, if ∀ j, x t.1 (e j) = t.2 then p t.1 else 0) +
      sep p x (e 0) (e k.succ) = ∑ i, p i := by
    unfold sep rate
    rw [Fintype.sum_prod_type,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h (c) : (∀ j, x i (e j) = c) ↔
        x i (e 0) = x i (e k.succ) ∧ x i (e 0) = c :=
      ⟨fun z => ⟨(z 0).trans (z k.succ).symm,z 0⟩,
        fun z j => (hm i z.1 _ (he.incident j)).trans z.2⟩
    rw [Fintype.sum_bool]
    simp only [h,diff]
    by_cases hz : x i (e 0) = x i (e k.succ)
    · rcases Bool.eq_false_or_eq_true (x i (e 0)) with heq|heq <;> simp [hz.symm,heq]
    · simp [hz]
  linarith

theorem median_masses (he : Ports g e) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (hx : ∀ i, Parity g (x i))
    {k : Fin 3} (hd : sep p x (e 0) (e k.succ) = 2/3)
    (hm : ∀ i, x i (e 0) = x i (e k.succ) → ∀ d ∈ star g none, x i d = x i (e 0))
    {u v : Fin 4} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v)
    (hr : ∀ z : Fin 4, z = 0 ∨ z = u ∨ z = v ∨ z = k.succ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 2/3 ∧
      ∀ j, (∑ i, if cutState (x i ∘ e) = j then p i else 0) = rootShare u v a b j := by
  let w := fun j => ∑ i, if cutState (x i ∘ e) = j then p i else 0
  have hn (j) : 0 ≤ w j := sum_nonneg fun i _ => by split <;> [exact hp i; exact le_rfl]
  have hk : w k.succ = 0 := by
    refine sum_eq_zero fun i _ => if_neg fun hs => ?_
    have ha := (state_same _ (he.even (hx i)) k).mpr (.inr hs)
    have hc := hm i ha
    have hz : cutState (x i ∘ e) = 0 := by
      simp [cutState,Function.comp_apply,hc _ (he.incident 1),hc _ (he.incident 2)]
    exact k.succ_ne_zero (hs.symm.trans hz)
  have h0 : w 0 = 1/3 := by
    have h : w 0 + w k.succ + sep p x (e 0) (e k.succ) = 1 := state_mass p x ht he hx k
    linarith
  have heq (j) : w j = rootShare u v (w u) (w v) j := by
    rcases hr j with rfl|rfl|rfl|h
    · simp [rootShare,h0,hu.symm,hv.symm]
    · simp [rootShare,hu,hne]
    · simp [rootShare,hv,hne.symm]
    · rw [h]
      by_cases h₁ : k.succ = u
      · simp [rootShare,h₁,hu,hne]
      by_cases h₂ : k.succ = v
      · simp [rootShare,h₂,hv,hne.symm]
      simp [rootShare,hk,h₁,h₂]
  refine ⟨w u,w v,hn u,hn v,?_,heq⟩
  have hw : ∑ j, w j = 1 := by
    unfold w
    rw [sum_comm]
    simpa only [sum_ite_eq,mem_univ,if_true] using ht
  rw [sum_congr rfl (fun j _ => heq j)] at hw
  simp only [rootShare,sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hw
  linarith

#print axioms median_masses

end
end RailBridge.Paired
