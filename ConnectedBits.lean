import IndependentTriple
import PartTriple

/-!
# One comparison for connected bit colors

The sum of five known labels gives the sixth label when the total is constant.
The local XOR rule permits at most one missing color.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : Fin 3 → E → Bool}

omit [Fintype V] [DecidableEq E] in
/-- The total and the values of the classes at their incident vertices give all labels. -/
theorem constant_of_present
    (hxor : ∀ e, x 2 e = (x 0 e ^^ x 1 e))
    (hmark : ∀ v, ∃ e ∈ star g v, ∃ d ∈ star g v,
      x 0 e ≠ x 0 d ∨ x 1 e ≠ x 1 d)
    {s : V} {L : Fin 3 × Bool → V → ZMod 2}
    (hsum : ∀ u v, (∑ j, L j u) = ∑ j, L j v)
    (hpresent : ∀ (j : Fin 3 × Bool) v,
      (∃ d ∈ star g v, x j.1 d = j.2) → L j v = L j s) :
    ∀ j u v, L j u = L j v := by
  let Present (v : V) (j : Fin 3 × Bool) : Prop :=
    ∃ d ∈ star g v, x j.1 d = j.2
  have absent_same : ∀ p q c : Bool, p ≠ c → q ≠ c → p = q := by decide
  have absent_color : ∀ p c a : Bool, p ≠ c → p ≠ a → c = a := by decide
  have hone (v : V) {j k : Fin 3 × Bool}
      (hj : ¬Present v j) (hk : ¬Present v k) : j = k := by
    obtain ⟨e,he,d,hd,hm⟩ := hmark v
    have hje : x j.1 e ≠ j.2 := fun h => hj ⟨e,he,h⟩
    have hjd : x j.1 d ≠ j.2 := fun h => hj ⟨d,hd,h⟩
    have hke : x k.1 e ≠ k.2 := fun h => hk ⟨e,he,h⟩
    have hkd : x k.1 d ≠ k.2 := fun h => hk ⟨d,hd,h⟩
    have hjeq : x j.1 e = x j.1 d := absent_same _ _ _ hje hjd
    have hkeq : x k.1 e = x k.1 d := absent_same _ _ _ hke hkd
    rcases j with ⟨i,c⟩
    rcases k with ⟨q,a⟩
    have hi : i = q := xor_unique_agreement hxor hm hjeq hkeq
    subst q
    have hca : c = a := absent_color _ _ _ hje hke
    exact Prod.ext rfl hca
  intro j v w
  have hbase (u : V) : L j u = L j s := by
    by_cases hj : Present u j
    · exact hpresent j u hj
    · have hother : ∀ k : Fin 3 × Bool, k ≠ j → L k u = L k s := by
        intro k hkj
        apply hpresent k u
        by_cases hk : Present u k
        · exact hk
        · exact (hkj (hone u hk hj)).elim
      have hrest : (∑ k ∈ (univ.erase j), L k u) =
          ∑ k ∈ (univ.erase j), L k s := by
        apply sum_congr rfl
        intro k hk
        exact hother k (ne_of_mem_erase hk)
      have htotal := hsum u s
      rw [← sum_erase_add univ (fun k => L k u) (mem_univ j),
        ← sum_erase_add univ (fun k => L k s) (mem_univ j), hrest] at htotal
      exact add_left_cancel htotal
  exact (hbase v).trans (hbase w).symm

omit [Fintype V] [DecidableEq E] in
/-- Local marks and connected color classes give independence for the six labels. -/
theorem separates_of_connected
    (hxor : ∀ e, x 2 e = (x 0 e ^^ x 1 e))
    (hmark : ∀ v, ∃ e ∈ star g v, ∃ d ∈ star g v,
      x 0 e ≠ x 0 d ∨ x 1 e ≠ x 1 d)
    (hlive : ∃ s, ∀ i c, ∃ d ∈ star g s, x i d = c)
    (hc : ∀ i c (z : V → Bool), Flat g (color (x i) c) z → ∀ u v,
      (∃ d ∈ star g u, x i d = c) → (∃ d ∈ star g v, x i d = c) → z u = z v) :
    Separates g (fun j : Fin 3 × Bool => color (x j.1) j.2)
      (fun (_ : Unit) _ => (1 : ZMod 2)) := by
  let Present (v : V) (j : Fin 3 × Bool) : Prop :=
    ∃ d ∈ star g v, x j.1 d = j.2
  obtain ⟨s,hs⟩ := hlive
  intro L hL hsum
  have hpresent (j : Fin 3 × Bool) (v : V) (hv : Present v j) : L j v = L j s := by
    let z : V → Bool := fun w => decide (L j w = L j s)
    have hz : Flat g (color (x j.1) j.2) z := by
      intro e he
      simp only [z]
      rw [hL j e he]
    have hzs : Present s j := hs j.1 j.2
    have heq := hc j.1 j.2 z hz v s hv hzs
    simpa [z] using heq

  exact constant_of_present hxor hmark (fun u v => by simpa using hsum () u v) hpresent

#print axioms separates_of_connected
end
end RailBridge.Paired
