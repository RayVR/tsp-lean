import GateRank
import GateParity

/-!
# Cost bounds on a monochrome path

A monochrome path of seven links needs five or more repairs.
In a 2-factor, the even links of the path need three or more repairs.
These counts give lower bounds on the cell costs.
-/

namespace GateRing
open Finset RailBridge

private lemma pay_le_one (H : Finset E) (a : E × E) : pay H a ≤ 1 :=
  Nat.min_le_left _ _

private lemma path_pay_sum {T H : Finset E} (ht : Connected edge (T ∪ H))
    (hb : Connected edge (Tᶜ ∪ H))
    (i : I) (s : Bool) (hm : ∀ j, Mono T (path i s j)) :
    5 ≤ pay H (path i s 0) + pay H (path i s 1) + pay H (path i s 2) +
      pay H (path i s 3) + pay H (path i s 4) + pay H (path i s 5) +
      pay H (path i s 6) := by
  have hj := joint_rank ht hb (onto_seven i s) (cover_seven i s) hm
  rw [Fintype.card_fin, Fin.sum_univ_seven] at hj
  omega

private lemma even_pay_of_alt {S H : Finset E} (hs : Connected edge (S ∪ H))
    (i : I) (s : Bool) (hm : ∀ j, Mono S (path i s j))
    (halt : ∀ j : Fin 7, (path i s j).1 ∈ S ↔ j.val % 2 ≠ 0) :
    3 ≤ pay H (path i s 0) + pay H (path i s 2) +
      pay H (path i s 4) + pay H (path i s 6) := by
  have hr := link_rank hs (onto_seven i s) (cover_seven i s) hm
  have hsum :
      (∑ j : Fin 7, if (path i s j).1 ∈ S then 1 else pay H (path i s j)) =
      ∑ j : Fin 7, if j.val % 2 ≠ 0 then 1 else pay H (path i s j) := by
    refine sum_congr rfl fun j _ => ?_
    simp [halt j]
  rw [Fintype.card_fin, hsum, Fin.sum_univ_seven] at hr
  simp [Fin.coe_ofNat_eq_mod] at hr
  omega

private lemma even_pay_sum {T H : Finset E} (ht : Connected edge (T ∪ H))
    (hb : Connected edge (Tᶜ ∪ H)) (hf : Factor T)
    (i : I) (s : Bool) (hm : ∀ j, Mono T (path i s j)) :
    3 ≤ pay H (path i s 0) + pay H (path i s 2) +
      pay H (path i s 4) + pay H (path i s 6) := by
  have ha := alternates hf i s hm
  by_cases h0 : (path i s 0).1 ∈ T
  · have hm' : ∀ j, Mono Tᶜ (path i s j) := fun j => by
      simpa [Mono] using not_congr (hm j)
    refine even_pay_of_alt hb i s hm' fun j => ?_
    simpa [h0] using not_congr (ha j)
  · refine even_pay_of_alt ht i s hm fun j => ?_
    simpa [h0] using ha j

/-- Each paid link needs one or more edge copies. -/
private lemma path_prices (H : Finset E) (i : I) (s : Bool) :
    let p := fun j => pay H (path i s j)
    let n := p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6
    n + 11 * (p 0 + p 6) ≤ spend price H i ∧
    7 * n ≤ spend evenPrice H i ∧ n ≤ spend (fun _ => 1) H i ∧
    6 * (p 0 + p 6) + p 2 + p 4 ≤ spend factorPrice H i := by
  have hh (j) : pay H (path i s j) ≤
      hit H (path i s j).1 + hit H (path i s j).2 := min_le_right _ _
  have a := hh 0
  have b := hh 1
  have c := hh 2
  have d := hh 3
  have e := hh 4
  have f := hh 5
  have g := hh 6
  cases s <;>
    simp [spend, price, evenPrice, factorPrice, path, Fin.sum_univ_succ] at a b c d e f g ⊢ <;>
    omega

/-- A monochrome path gives lower bounds on the four cell costs. -/
theorem path_charge {T H : Finset E} (ht : Connected edge (T ∪ H))
    (hb : Connected edge (Tᶜ ∪ H))
    (i : I) (s : Bool) (hm : ∀ j, Mono T (path i s j)) :
    5 ≤ spend price H i ∧ 35 ≤ spend evenPrice H i ∧ 5 ≤ spend (fun _ => 1) H i ∧
    (Factor T → 16 ≤ spend price H i ∧ 8 ≤ spend factorPrice H i) := by
  have htot := path_pay_sum ht hb i s hm
  obtain ⟨hpr,hev,hon,hfa⟩ := path_prices H i s
  dsimp only at hpr hev hon hfa
  refine ⟨by omega, by omega, by omega, fun hf => ?_⟩
  have heven := even_pay_sum ht hb hf i s hm
  have hc0 := pay_le_one H (path i s 0)
  have hc2 := pay_le_one H (path i s 2)
  have hc4 := pay_le_one H (path i s 4)
  have hc6 := pay_le_one H (path i s 6)
  exact ⟨by omega, by omega⟩

#print axioms path_charge

end GateRing
