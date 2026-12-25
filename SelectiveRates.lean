import OddInterior
import ForkRates

/-!
# A choice of low frequencies with odd degrees

Omit up to two edges. Keep a high frequency on the mate of each
omission. At each vertex the number of low frequencies is zero or odd.
All rates use thirds.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {d f : E} {M : V → Finset E} {S : Finset E}

omit [Fintype V] in
theorem protect_mates (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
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
private theorem low_degree_parity (v : V) (D : Finset E)
    (hS : ((S \ D) ∩ star g v).card = 0 ∨ Odd ((S \ D) ∩ star g v).card) :
    let p (a : E) : ℕ := if a ∈ D then 0 else if a ∈ S then 1 else 2
    Odd (∑ a ∈ star g v, p a) ∨ ∀ a ∈ star g v, Even (p a) := by
  intro p
  have h : (star g v).filter (fun a => Odd (p a)) = (S \ D) ∩ star g v := by
    ext a
    by_cases ha : a ∈ D <;> by_cases hs : a ∈ S <;> simp [p,ha,hs,and_comm,and_left_comm,and_assoc,Nat.odd_iff]
  rw [odd_sum_iff_odd_card_odd,h]
  rcases hS with hz|ho
  · right
    intro a ha
    by_contra he
    have hm : a ∈ (S \ D) ∩ star g v :=
      h ▸ mem_filter.mpr ⟨ha,Nat.not_even_iff_odd.mp he⟩
    exact (ne_of_gt (card_pos.mpr ⟨a,hm⟩)) hz
  exact .inl ho

/-- Up to two omissions are possible. Each half with an omission
must contain another edge at the high frequency. -/
theorem selective_rates (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2) {D : Finset E} (hD : D.card ≤ 2)
    (hS : ∀ v, ((S \ D) ∩ star g v).card = 0 ∨ Odd ((S \ D) ∩ star g v).card)
    (hkeep : ∀ v B, B = M v ∨ B = star g v \ M v → ∀ d ∈ B, d ∈ D →
      ∃ a ∈ B, a ∉ D ∧ a ∉ S) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ a, (∑ i, if a ∈ X i then 1 else 0 : ℕ) =
        q * (if a ∈ D then 0 else if a ∈ S then 1 else 2)) ∧
      (∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0 : ℕ) = 2*q) ∧
      ∀ v, ∀ B ⊆ star g v, B.card = 2 →
        (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) ≤ 2*q := by
  let p (a : E) : ℕ := if a ∈ D then 0 else if a ∈ S then 1 else 2
  have hp (a) : p a ≤ 2 := by unfold p; split_ifs <;> decide
  have ht (v) (B : Finset E) (hb : B = M v ∨ B = star g v \ M v) : PairTriangle 3 p B 2 := by
    have hB : B ⊆ star g v ∧ B.card = 2 := by
      rcases hb with rfl|rfl
      · exact hm v
      exact ⟨sdiff_subset,by rw [card_sdiff (hm v).1,hg.degree,(hm v).2]⟩
    have hlo : 2 ≤ ∑ a ∈ B, p a := by
      by_cases hd : ∃ d ∈ B, d ∈ D
      · obtain ⟨d,hd,hD'⟩ := hd
        obtain ⟨a,ha,haD,haS⟩ := hkeep v B hb d hd hD'
        exact (show 2 ≤ p a by simp [p,haD,haS]).trans
          (single_le_sum (fun _ _ => Nat.zero_le _) ha)
      have hh := sum_le_sum (s := B) (f := fun _ => 1) (g := p) fun a ha => by
        have hne : a ∉ D := fun h => hd ⟨a,ha,h⟩
        change 1 ≤ p a
        simp only [p,hne,ite_false]
        split_ifs <;> decide
      simpa [hB.2] using hh
    have hhi := sum_le_sum (s := B) fun a _ => hp a
    simp only [sum_const,smul_eq_mul,hB.2] at hhi
    exact ⟨hlo,by omega,fun a _ => by have := hp a; omega⟩
  obtain ⟨q,hq,X,hX,hfreq,hmark⟩ := spread_rates hg hl h6 hn hm (r := 1) (l := 1)
    (by decide) le_rfl hp (D := D)
    (by intro _ _ _ _ h _; omega)
    (by intro a ha; unfold p; split_ifs <;> omega)
    (fun v => ⟨ht v _ (.inl rfl),ht v _ (.inr rfl)⟩)
  exact ⟨q,hq,X,hX,hfreq,fun v => (hmark v).trans (mul_comm _ _),
    fun v => odd_rate_pair hg hX hfreq (low_degree_parity v D (hS v))⟩

#print axioms selective_rates

end
end RailBridge.Paired
