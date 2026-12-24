import OddInterior
import ForkRates

/-!
# A free choice of the low frequencies on a matching

Omit one edge and give the other comparison edge rate two.
Protect the mate of the omission at each nonroot end. A matching
of other interior edges can have rate one. All rates use thirds.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {d f : E} {M : V → Finset E} {S : Finset E}

omit [Fintype V] in
private theorem protect_mates (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2) (u : V) (d f : E) :
    ∃ K : Finset E, K.card ≤ 2 ∧ (d ∈ star g u → f ∈ K) ∧
      ∀ v, v ≠ u → ∀ B, B = M v ∨ B = star g v \ M v → d ∈ B →
        ∃ a ∈ K, B = {d,a} := by
  have hex (v) : ∃ a : E, (v = u → a = f) ∧
      (v ≠ u → d ∈ star g v → ∀ B, B = M v ∨ B = star g v \ M v → d ∈ B → B = {d,a}) := by
    by_cases hv : v = u
    · exact ⟨f,fun _ => rfl,fun h => (h hv).elim⟩
    by_cases hd : d ∈ star g v
    · obtain ⟨a,_,ha⟩ := one_mate hg (hm v) hd
      exact ⟨a,fun h => (hv h).elim,fun _ _ => ha⟩
    exact ⟨f,fun _ => rfl,fun _ h => (hd h).elim⟩
  choose a ha hb using hex
  let K : Finset E := {a (g d).1,a (g d).2}
  have hk (v) (hv : d ∈ star g v) : a v ∈ K := by
    rcases (star_iff hl).mp hv with h|h <;> simp [K,← h]
  refine ⟨K,by simpa [K] using card_insert_le (a (g d).1) ({a (g d).2} : Finset E),
    fun h => ha u rfl ▸ hk u h,fun v hv B hB hd => ?_⟩
  have hd' : d ∈ star g v := (show B ⊆ star g v from hB.elim
    (fun h => h.symm ▸ (hm v).1) (fun h => h.symm ▸ sdiff_subset)) hd
  exact ⟨a v,hk v hd',hb v hv hd' B hB hd⟩

omit [Fintype V] in
private theorem matching_parity (v : V) (hS : (S ∩ star g v).card ≤ 1) (d : E) :
    let p (a : E) : ℕ := if a = d then 0 else if a ∈ S then 1 else 2
    Odd (∑ a ∈ star g v, p a) ∨ ∀ a ∈ star g v, Even (p a) := by
  intro p
  by_cases he : ∃ a ∈ star g v, a ≠ d ∧ a ∈ S
  · obtain ⟨a,ha,had,haS⟩ := he
    left
    rw [← add_sum_erase _ p ha,show p a = 1 by simp [p,had,haS]]
    refine (show Odd 1 by decide).add_even (Finset.even_sum p fun b h => ?_)
    have hb : b ∉ S := fun hb => (mem_erase.mp h).1
      (card_le_one.mp hS _ (mem_inter.mpr ⟨hb,(mem_erase.mp h).2⟩) _ (mem_inter.mpr ⟨haS,ha⟩))
    by_cases h' : b = d <;> simp [p,h',hb]
  right
  intro a ha
  by_cases h : a = d
  · simp [p,h]
  simp [p,h,show a ∉ S from fun h' => he ⟨a,ha,h,h'⟩]

/-- The exceptional set has at most two edges. The matching can
meet the omitted edge at a vertex on the other half of the split. -/
theorem selective_rates (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2) (u : V) (d f : E) :
    ∃ K : Finset E, K.card ≤ 2 ∧ (d ∈ star g u → f ∈ K) ∧
      ∀ S : Finset E, Disjoint S K → Disjoint S (star g u) →
        (∀ v, (S ∩ star g v).card ≤ 1) →
        ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
          (∀ i, EvenState g (X i)) ∧
          (∀ a, (∑ i, if a ∈ X i then 1 else 0 : ℕ) =
            q * (if a = d then 0 else if a ∈ S then 1 else 2)) ∧
          (∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0 : ℕ) = 2*q) ∧
          ∀ v, ∀ B ⊆ star g v, B.card = 2 →
            (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) ≤ 2*q := by
  obtain ⟨K,hK,hf,hkeep⟩ := protect_mates hg hl hm u d f
  refine ⟨K,hK,hf,fun S hs hu hS => ?_⟩
  let p (a : E) : ℕ := if a = d then 0 else if a ∈ S then 1 else 2
  have hp (a) : p a ≤ 2 := by unfold p; split_ifs <;> decide
  have ht (v) (B : Finset E) (hb : B = M v ∨ B = star g v \ M v) : PairTriangle 3 p B 2 := by
    have hB : B ⊆ star g v ∧ B.card = 2 := by
      rcases hb with rfl|rfl
      · exact hm v
      exact ⟨sdiff_subset,by rw [card_sdiff (hm v).1,hg.degree,(hm v).2]⟩
    have hlo : 2 ≤ ∑ a ∈ B, p a := by
      by_cases hd : d ∈ B
      · obtain ⟨a,ha,hpair⟩ : ∃ a ∉ S, B = {d,a} := by
          by_cases hv : v = u
          · obtain ⟨a,ha⟩ := card_eq_one.mp
              (show (B.erase d).card = 1 by rw [card_erase_of_mem hd,hB.2])
            have he : B = {d,a} := by rw [← ha,insert_erase hd]
            exact ⟨a,disjoint_right.mp hu (hv ▸ hB.1 (by rw [he]; simp)),he⟩
          obtain ⟨a,ha,ha'⟩ := hkeep v hv B hb hd
          exact ⟨a,disjoint_right.mp hs ha,ha'⟩
        have hne : d ≠ a := by
          intro h
          have := hB.2
          simp [hpair,h] at this
        rw [hpair,sum_pair hne]
        simp [p,hne.symm,ha]
      have hh := sum_le_sum (s := B) (f := fun _ => 1) (g := p) fun a ha => by
        have hne : a ≠ d := fun h => hd (h ▸ ha)
        change 1 ≤ p a
        simp only [p,hne,ite_false]
        split_ifs <;> decide
      simpa [hB.2] using hh
    have hhi := sum_le_sum (s := B) fun a _ => hp a
    simp only [sum_const,smul_eq_mul,hB.2] at hhi
    exact ⟨hlo,by omega,fun a _ => by have := hp a; omega⟩
  obtain ⟨q,hq,X,hX,hfreq,hmark⟩ := spread_rates hg hl h6 hn hm (r := 1) (l := 1)
    (by decide) le_rfl hp (D := {d})
    (by intro _ _ _ _ h _; rw [card_singleton]; omega)
    (by intro a ha; simp only [mem_singleton] at ha; unfold p; split_ifs <;> omega)
    (fun v => ⟨ht v _ (.inl rfl),ht v _ (.inr rfl)⟩)
  exact ⟨q,hq,X,hX,hfreq,fun v => (hmark v).trans (mul_comm _ _),
    fun v => odd_rate_pair hg hX hfreq (matching_parity v (hS v) d)⟩

#print axioms selective_rates

end
end RailBridge.Paired
