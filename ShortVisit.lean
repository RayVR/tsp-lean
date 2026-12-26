import OneRepeat
import PathCounts

/-!
# A length test on a block

A connected row with two boundary pins can use as many edges as
there are internal vertices. It can then have one repeated visit.
Every other vertex has degree two after addition of the pins.
-/

namespace CutParityLaw.Six
open Finset RailBridge RailBridge.Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {x : V} {b : E → ℕ} {c : Fin 4 → ℕ}

variable [Fintype V] {p : Pattern} {L : Finset E}

omit [DecidableEq E] in
private theorem repeat_bound {M : E → ℕ} (hr : RegularShore g a)
    (hp : p.1 < 3) (h : Fills g a p M) (hn : (∑ e, M e) ≤ Fintype.card V) :
    ∀ u v : V, u ≠ v →
      crossing g M (fun w => decide (w = u)) + pins p ((fun w => decide (w = u)) ∘ a) +
      (crossing g M (fun w => decide (w = v)) + pins p ((fun w => decide (w = v)) ∘ a)) ≤ 6 := by
  intro u v huv
  let d (w : V) := crossing g M (fun y => decide (y = w)) +
    pins p ((fun y => decide (y = w)) ∘ a)
  have ht : pins p (fun _ => true) = 2 := by
    exact (show ∀ p : Pattern, p.1 < 3 → pins p (fun _ => true) = 2 by
      simp only [pins,Fin.sum_univ_four]; decide) _ hp
  have hx := incidence_pins hr.loopless a M p (fun _ => true)
  rw [show ((fun _ : V => true) ∘ a) = (fun _ => true) from rfl,ht] at hx
  have hy : crossing g M (fun _ => true) = 0 := by simp [crossing]
  simp only [hy,zero_add,if_true,and_self] at hx
  change (∑ v, d v) = _ at hx
  let S := ({u,v} : Finset V)
  have hb := sum_le_sum (s := Sᶜ) (f := fun _ => 2) (g := d)
    (fun w _ => row_cut h hp _ ⟨w,by simp⟩)
  rw [sum_const,smul_eq_mul,card_compl,show S.card = 2 from card_pair huv] at hb
  rw [← sum_add_sum_compl S d,show (∑ v ∈ S, d v) = d u + d v by simp [S,huv]] at hx
  change d u + d v ≤ 6
  omega

/-- On a simple quartic atom, only the length of the first walk matters.
One extra edge beyond a spanning path is permitted. -/
theorem short_visit (hr : RegularShore g a) (ha : Function.Injective a)
    (h₆ : ∀ z : V → Bool, 2 ≤ (univ.filter fun i => z i).card →
      (∃ i, z i = false) → 6 ≤ outlet g a z)
    (hp : p.1 < 3) (hL : Fills g a p (fun e => (decide (e ∈ L)).toNat))
    (hlen : L.card ≤ Fintype.card V) :
    Prescribes g a p (fun e => (decide (e ∈ L)).toNat) := by
  let M (e) := (decide (e ∈ L)).toNat
  have hM : ∀ e, M e ≤ 1 := fun _ => (show ∀ b : Bool, b.toNat ≤ 1 by decide) _
  let d (v : V) := crossing g M (fun w => decide (w = v)) +
    pins p ((fun w => decide (w = v)) ∘ a)
  have hbad (z : V → Bool) (v : V) (hv : z v = true) :
      6 ≤ outlet g a z ∨ crossing g M z + pins p (z ∘ a) + 2 ≤ outlet g a z ∨ d v = 4 := by
    by_cases h : ∃ u, z u = false
    · by_cases hw : 2 ≤ (univ.filter fun i => z i).card
      · exact Or.inl (h₆ z hw h)
      have heq : z = fun u => decide (u = v) := by
        funext u
        by_cases hu : z u = true
        · have hu' : u = v := card_le_one.mp (by omega : (univ.filter fun i => z i).card ≤ 1)
            u (mem_filter.mpr ⟨mem_univ _,hu⟩) v (mem_filter.mpr ⟨mem_univ _,hv⟩)
          simp [hu',hv]
        simp [show u ≠ v from fun h => hu (h ▸ hv),hu]
      let w (u) := decide (u = v)
      have h₄ : outlet g a w = 4 := hr.single v w (by simp [w])
      have hle : d v ≤ outlet g a w := by
        refine add_le_add (sum_le_sum fun e _ => ?_) (sum_le_sum fun j _ => ?_)
        · split
          · exact hM e
          exact le_rfl
        exact (show ∀ a b : Bool, (if a then b.toNat else 0) ≤ a.toNat by decide) _ _
      have hev : Even (d v) := hL.even w
      obtain ⟨m,hm⟩ := hev
      rw [heq]
      change 6 ≤ outlet g a w ∨ d v + 2 ≤ outlet g a w ∨ d v = 4
      omega
    have heq : z = fun _ => true := by
      funext u; cases hu : z u
      · exact (h ⟨u,hu⟩).elim
      rfl
    have ht : pins p (fun _ => true) = 2 := by
      exact (show ∀ p : Pattern, p.1 < 3 → pins p (fun _ => true) = 2 by
        simp only [pins,Fin.sum_univ_four]; decide) _ hp
    rw [heq]
    right; left
    simpa [crossing,Function.comp_def,ht] using hr.cut (fun _ => true) ⟨v,rfl⟩
  by_cases hx : ∃ x, d x = 4
  · obtain ⟨x,hx⟩ := hx
    apply one_repeat (x := x) hr hp hM hL _ hx
    · rintro z ⟨v,hv,hne⟩
      rcases hbad z v hv with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      have hs : ∑ e, M e = L.card := by
        have hm (e) : M e = if e ∈ L then 1 else 0 := by by_cases h : e ∈ L <;> simp [M,h]
        simp [hm]
      have hi : d v + d x ≤ 6 := repeat_bound hr hp hL (hs.trans_le hlen) v x hne
      omega
    refine card_le_one.mpr (fun i hi j hj => ha ?_)
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hc : LeavesTwo g a L p 6 := by
    rintro z ⟨v,hv⟩
    rcases hbad z v hv with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    exact (hx ⟨v,h⟩).elim
  exact ((hc.unpriced (path_connected hL) hr hp).first_row hL).prescribes

#print axioms short_visit

end
end CutParityLaw.Six
