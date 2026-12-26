import VisitRows
import ReserveJoin
import TripleCorners

/-!
# A fixed first walk with one vertex of degree four

Omit a pin at the root or transmit the three parity requests to
a parent. The repeated vertex can be next to the root. The only
exception to the four-edge test is the cut at that vertex.
-/

namespace CutParityLaw.Six
open Finset RailBridge RailBridge.Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {x : V} {b : E → ℕ} {c : Fin 4 → ℕ}

variable {M : E → ℕ} {p : Pattern}

omit [DecidableEq E] in
theorem cut_complement (a : Fin 4 → V) (p : Pattern) (g : E → V × V) (M : E → ℕ)
    (h : ∀ e, M e ≤ 1) (S : Finset V) :
    loadCut g a (fun e => 2 - M e) (fun j => 2 - (parity p j).toNat) S +
      (crossing g M (fun v => decide (v ∈ S)) +
        pins p ((fun v => decide (v ∈ S)) ∘ a)) =
      2 * outlet g a (fun v => decide (v ∈ S)) := by
  rw [loadCut_eq]
  simp only [outlet,crossing,pins,Function.comp_apply,decide_eq_true_eq]
  rw [add_add_add_comm,mul_add,← sum_add_distrib,← sum_add_distrib,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    have := h e
    split <;> omega
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : a j ∈ S <;> cases parity p j <;> simp [hj]

omit [DecidableEq E] in
theorem star_size (hr : RegularShore g a) (x : V) :
    (border g {x}).card + (univ.filter fun j => a j = x).card = 4 := by
  have h := hr.single x (fun v => decide (v = x)) (by simp)
  have hx := loadCut_eq g a (fun _ => 1) (fun _ => 1) {x}
  have hy (c : Bool) : c.toNat = if c then 1 else 0 := by cases c <;> rfl
  simp only [outlet,hy,decide_eq_true_eq] at h
  simp only [mem_singleton] at hx
  rw [h] at hx
  simpa [loadCut] using hx

variable [Fintype V]

/-- The first row can contain one repeated vertex. A cut other than
its singleton cut must leave two unused copies or have size six or more. -/
theorem one_repeat (hr : RegularShore g a) (hp : p.1 < 3)
    (hm : ∀ e, M e ≤ 1) (hM : Fills g a p M)
    (hpin : (univ.filter fun j => a j = x).card ≤ 1)
    (hx : crossing g M (fun v => decide (v = x)) +
        pins p ((fun v => decide (v = x)) ∘ a) = 4)
    (hc : ∀ z : V → Bool, (∃ v, z v = true ∧ v ≠ x) → 6 ≤ outlet g a z ∨
      crossing g M z + pins p (z ∘ a) + 2 ≤ outlet g a z) :
    Prescribes g a p M := by
  let b e := 2 - M e
  let c (j) := 2 - (parity p j).toNat
  have hstar := star_size hr x
  have h₄ : loadCut g a b c {x} = 4 := by
    have he := cut_complement a p g M hm {x}
    simp only [mem_singleton] at he
    rw [hx,hr.single x _ (by simp)] at he
    change loadCut g a b c {x} + _ = _ at he
    omega
  have h₆ : (∑ j, c j) = 6 := by
    exact (show ∀ p : Pattern, p.1 < 3 → (∑ j, (2 - (parity p j).toNat)) = 6 by
      simp only [Fin.sum_univ_four]; decide) _ hp
  have hunit : ∀ e ∈ border g {x}, b e = 1 := by
    have hb (e) (_ : e ∈ border g {x}) : 1 ≤ b e := by unfold b; have := hm e; omega
    have hp' : (univ.filter fun j => a j = x).card ≤ ∑ j, if a j ∈ ({x} : Finset V) then c j else 0 := by
      rw [card_filter]
      apply sum_le_sum
      intro j _
      by_cases h : a j = x <;> cases he : parity p j <;> simp [c,h,he]
    have he : ∑ _ ∈ border g {x}, 1 = ∑ e ∈ border g {x}, b e := by
      refine le_antisymm (sum_le_sum hb) ?_
      simp only [sum_const,smul_eq_mul,Nat.cast_id,mul_one]
      unfold loadCut at h₄
      omega
    exact fun e h => ((sum_eq_sum_iff_of_le hb).mp he e h).symm
  refine visit_rows (b := b) (fun e => by unfold b; have := hm e; omega)
    hM hunit h₄ h₆ ?_ ?_ hpin hstar
  · rintro S ⟨v,hv,hne⟩
    let z (v : V) := decide (v ∈ S)
    have hz : z v = true := by simp [z,hv]
    have h₁ := hc z ⟨v,hz,hne⟩
    have h₂ := hr.cut z ⟨v,hz⟩
    have h₃ : crossing g M z + pins p (z ∘ a) ≤ outlet g a z := by
      refine add_le_add (sum_le_sum fun e _ => ?_) (sum_le_sum fun j _ => ?_)
      · split
        · exact hm e
        exact le_rfl
      exact (show ∀ a b : Bool, (if a then b.toNat else 0) ≤ a.toNat by decide) _ _
    have he : loadCut g a b c S + (crossing g M z + pins p (z ∘ a)) = 2 * outlet g a z :=
      cut_complement a p g M hm S
    omega
  intro S
  apply (Nat.even_add.mp (show Even (loadCut g a b c S +
    (crossing g M (fun v => decide (v ∈ S)) + pins p ((fun v => decide (v ∈ S)) ∘ a))) by
      rw [show loadCut g a b c S + _ = _ from cut_complement a p g M hm S]
      exact even_two_mul _)).mpr
  exact hM.even _

#print axioms one_repeat

end
end CutParityLaw.Six
