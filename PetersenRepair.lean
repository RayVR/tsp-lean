import PetersenRails
import PetersenTours
import SharedRailStep

/-!
# A sharp rail obstruction for Petersen repairs

The budget on each long rail determines how many perfect matchings contain it.
The spoke count excludes each odd scale.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Equiv.Perm (I × Bool)} {M : Finset I} {r n m : ℕ}

/-- The rails in a given matching have count 2r. The other rails have count r. -/
theorem weighted_cover_of_rail_cuts [Nonempty I] (hmr : 4 * r ≤ m)
    (hlong : 2 * r < n) (hM : Matching R M)
    (a : Fin m → I → Fin n → ℕ)
    (ha : ∀ j, RailCuts R (a j))
    (hstep : ∀ i s, (∑ j, a j i s) ≤ m + (1 + if i ∈ M then 1 else 0) * r)
    (homit : ∀ i, (univ.filter fun j => ∃ s, a j i s = 0).card ≤
      (1 + if i ∈ M then 1 else 0) * r) :
    m = 4 * r ∧ ∃ D : Fin m → Finset I,
      (∀ j, Matching R (D j)) ∧
      ∀ i, (univ.filter fun j => i ∈ D j).card =
        (1 + if i ∈ M then 1 else 0) * r := by
  classical
  have hcommon (i : I) : ∃ s, ∀ j, 0 < a j i s := by
    have hz (j s t) (hs : a j i s = 0) (ht : a j i t = 0) : s = t := by
      by_contra hne
      have htwo := ((ha j).1 i s t hne).1
      omega
    apply common_step (k := (1 + if i ∈ M then 1 else 0) * r)
      (a := fun j => a j i)
    · split <;> omega
    · exact hz
    · exact homit i
  choose s hs using hcommon
  let D : Fin m → Finset I :=
    fun j => univ.filter fun i => a j i (s i) % 2 = 0
  have hu (i : I) : (univ.filter fun j => i ∈ D j).card ≤
      (1 + if i ∈ M then 1 else 0) * r := by
    have hrow (j) : 1 + (if i ∈ D j then 1 else 0) ≤ a j i (s i) := by
      have hp := hs i j
      simp only [D, mem_filter, mem_univ, true_and]
      split
      · omega
      · omega
    have hsum := (sum_le_sum (s := univ) fun j _ => hrow j).trans (hstep i (s i))
    rw [sum_add_distrib, ← card_filter, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hsum
    by_cases hi : i ∈ M <;> simp [hi] at hsum ⊢ <;> omega
  let t : Fin n := ⟨0, by omega⟩
  have hparity (j) (i : I) : a j i t % 2 = a j i (s i) % 2 := by
    by_cases heq : t = s i
    · rw [heq]
    · have heven := ((ha j).1 i t (s i) heq).2
      omega
  have hhit (j) (p : I × Bool) : 1 ≤ Hits R (D j) p := by
    have heven := (ha j).2 p t
    have h₀ := hparity j p.1
    have h₁ := hparity j (R p).1
    have h₂ := hparity j (R (R p)).1
    simp only [Hits, D, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  have hsum (p : I × Bool) : (∑ q, Hits R (D q) p) ≤ 4 * r := by
    simp only [Hits, sum_add_distrib, ← card_filter]
    have h₀ := hu p.1
    have h₁ := hu (R p).1
    have h₂ := hu (R (R p)).1
    have hm := hM p
    unfold Hits at hm
    by_cases hm₀ : p.1 ∈ M <;> by_cases hm₁ : (R p).1 ∈ M <;>
      by_cases hm₂ : (R (R p)).1 ∈ M <;>
      simp [hm₀, hm₁, hm₂] at hm h₀ h₁ h₂ <;>
      omega
  have hsize : m = 4 * r := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have h := (sum_le_sum (s := univ) fun j _ => hhit j (i,false)).trans (hsum _)
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
      le_antisymm h (by simpa using hmr)
  refine ⟨hsize,?_⟩
  have hd (j) : Matching R (D j) := by
    intro p
    have hmax := hsum p
    apply Classical.byContradiction
    intro hne
    have hlt := sum_lt_sum (s := univ) (fun q _ => hhit q p)
      ⟨j, mem_univ _, lt_of_le_of_ne (hhit j p) (Ne.symm hne)⟩
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega
  refine ⟨D, hd, ?_⟩
  intro i
  let p : I × Bool := (i, false)
  have hsum : (∑ j, Hits R (D j) p) = 4 * r := by
    calc
      (∑ j, Hits R (D j) p) = ∑ _j : Fin m, 1 := by
        apply sum_congr rfl
        intro j _
        exact hd j p
      _ = 4 * r := by simpa using hsize
  simp only [Hits, sum_add_distrib, ← card_filter] at hsum
  have h₀ := hu p.1
  have h₁ := hu (R p).1
  have h₂ := hu (R (R p)).1
  have hm := hM p
  unfold Hits at hm
  change (univ.filter fun j => p.1 ∈ D j).card =
    (1 + if p.1 ∈ M then 1 else 0) * r
  by_cases hm₀ : p.1 ∈ M <;> by_cases hm₁ : (R p).1 ∈ M <;>
    by_cases hm₂ : (R (R p)).1 ∈ M <;>
    simp [hm₀, hm₁, hm₂] at hm h₀ h₁ h₂ ⊢ <;>
    omega

#print axioms weighted_cover_of_rail_cuts

end

end RailBridge.Subdivision

namespace Petersen

open Finset RailBridge.Subdivision

noncomputable section

/-- The sharp budget on the Petersen rails forces the list size to be divisible by eight. -/
theorem repair_divisible {r n m : ℕ} (hmr : 4 * r ≤ m) (hlong : 2 * r < n)
    (a : Fin m → Edge → Fin n → ℕ)
    (ha : ∀ j, RailCuts rotor (a j))
    (hstep : ∀ e s, (∑ j, a j e s) ≤ m + (if e ∈ allSpokes then 2 else 1) * r)
    (homit : ∀ e, (univ.filter fun j => ∃ s, a j e s = 0).card ≤
      (if e ∈ allSpokes then 2 else 1) * r) :
    8 ∣ m := by
  classical
  have hmatching : Matching rotor allSpokes :=
    (matching_iff_factor allSpokes).mpr allSpokes_isFactor
  have hstep' (e s) : (∑ j, a j e s) ≤
      m + (1 + if e ∈ allSpokes then 1 else 0) * r := by
    by_cases he : e ∈ allSpokes <;> simpa [he] using hstep e s
  have homit' (e) : (univ.filter fun j => ∃ s, a j e s = 0).card ≤
      (1 + if e ∈ allSpokes then 1 else 0) * r := by
    by_cases he : e ∈ allSpokes <;> simpa [he] using homit e
  obtain ⟨hsize, D, hD, hcount⟩ := weighted_cover_of_rail_cuts hmr hlong hmatching a ha hstep' homit'
  have hfactor (j) : IsFactor (D j) := (matching_iff_factor (D j)).mp (hD j)
  let A : Finset (Fin m) :=
    univ.filter fun j => (spokeSet (D j)).card = 5
  have hdouble : ∑ j, (spokeSet (D j)).card = 10 * r := by
    simp only [spokeSet, card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    have hspoke (i : Fin 5) :
        (univ.filter fun j => spokeEdge i ∈ D j).card = 2 * r := by
      have hmem : spokeEdge i ∈ allSpokes := by
        fin_cases i <;> decide
      simpa [hmem] using hcount (spokeEdge i)
    simp_rw [hspoke, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hshape (j) :
      (spokeSet (D j)).card = 1 + 4 * (if j ∈ A then 1 else 0) := by
    rcases factor_spoke_count (hfactor j) with h | h <;> simp [A, h]
  simp only [hshape, sum_add_distrib, ← mul_sum, ← card_filter, sum_const,
    smul_eq_mul, card_univ, Fintype.card_fin, mul_one,
    filter_mem_eq_inter, univ_inter] at hdouble
  have heven : Even (3 * r) := ⟨A.card, by omega⟩
  obtain ⟨t,ht⟩ := (Nat.even_mul.mp heven).resolve_left (by decide)
  exact ⟨t, by omega⟩

#print axioms repair_divisible

end

end Petersen

/-!
# A limit on the number of walks in a vertex repair

The initial set has two gaps at adjacent steps on rail 5. The two gaps isolate one vertex.
At all other steps, the set uses two copies on spokes and one copy on other rails.
-/

namespace Petersen.Repair

open Finset RailBridge Subdivision CutParityLaw

noncomputable section

variable {n m : ℕ}

/-- The two cap edges at the matched port. -/
def cap (M : Finset Edge) (p : Port) : ℕ :=
  if p.1 ∈ M ∨ (rotor p).1 ∈ M then 1 else 0

def initial (n : ℕ) : Copy n → ℕ
  | .inl (i,s,b) =>
    if i = 5 ∧ s.val < 2 then 0 else if i ∈ allSpokes ∨ b = false then 1 else 0
  | .inr p => cap allSpokes p

private theorem cap_cost (i : Edge) :
    (∑ p ∈ LineCore.incident rotor i, cap allSpokes p) =
      if i ∈ allSpokes then 4 else 2 := by
  obtain ⟨h₁,h₂,hd,hu,h₃⟩ := LineCore.split rotor_ne i
  rw [← hu, sum_union hd, LineCore.side_sum rotor_ne rotor_three,
    LineCore.side_sum rotor_ne rotor_three]
  clear h₁ h₂ hd hu h₃
  revert i
  decide +kernel

/-- The four edges at the missing vertex give an even count of walks. -/
private theorem count_even (hn : 3 ≤ n) (w : Fin m → Copy n → ℕ)
    (hf : ∀ j, Full (w j))
    (hw : ∀ e, 4 * (∑ j, w j e) ≤ m * (2 + initial n e)) : 2 ∣ m := by
  let s : Fin n := ⟨0, by omega⟩
  let t : Fin n := ⟨1, by omega⟩
  have hst : s ≠ t := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  have hcut := sum_le_sum (s := univ) fun j _ => ((hf j).cuts.1 5 s t hst).1
  simp only [step, sum_add_distrib, sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hcut
  have hh (u : Fin n) (hu : u.val < 2) (b : Bool) :
      4 * (∑ j, w j (.inl (5,u,b))) ≤ m * 2 := by
    simpa [initial,hu] using hw (.inl (5,u,b))
  have hs := hh s (show 0 < 2 by decide)
  have ht := hh t (show 1 < 2 by decide)
  have hs₁ := hs true
  have hs₂ := hs false
  have ht₁ := ht true
  have ht₂ := ht false
  omega

/-- Each edge has mean load at most one half, or three quarters on the initial set.
The length condition forces a common step on each rail. The list size is then a multiple of eight. -/
theorem denominator (hn : 3 ≤ n) (hlong : 2 * (m / 4) < n) (w : Fin m → Copy n → ℕ)
    (hf : ∀ j, Full (w j))
    (hw : ∀ e, 4 * (∑ j, w j e) ≤ m * (2 + initial n e)) : 8 ∣ m := by
  have hm := count_even hn w hf hw
  have hb (e : Copy n) :
      (∑ j, w j e) ≤ m / 2 + m / 4 * initial n e := by
    have he := hw e
    have hu : initial n e = 0 ∨ initial n e = 1 := by
      rcases e with ⟨i,s,b⟩|p <;> simp only [initial,cap] <;> split_ifs <;> simp
    rcases hu with h|h <;> rw [h] at he ⊢ <;> omega
  refine repair_divisible (Nat.mul_div_le m 4) hlong (fun j => step (w j))
    (fun j => (hf j).cuts) ?_ ?_
  · intro i s
    simp only [step, sum_add_distrib]
    refine (add_le_add (hb (.inl (i,s,true))) (hb (.inl (i,s,false)))).trans ?_
    by_cases h : i = 5 ∧ s.val < 2 <;> by_cases hi : i ∈ allSpokes <;>
      simp [initial,hi,h] <;> omega
  · intro i
    have hsum := sum_le_sum (s := univ) fun j _ => (hf j).omission i
    simp_rw [rail_crossing] at hsum
    rw [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, sum_comm] at hsum
    have hcap := sum_le_sum (s := LineCore.incident rotor i)
      fun p _ => hb (Sum.inr p)
    obtain ⟨_,_,_,_,hcard⟩ := LineCore.split rotor_ne i
    simp only [initial] at hcap
    rw [sum_add_distrib, sum_const, hcard, smul_eq_mul, ← mul_sum, cap_cost] at hcap
    have h := hsum.trans hcap
    by_cases hi : i ∈ allSpokes <;> simp only [hi, if_true, if_false] at h ⊢ <;> omega

theorem no_four (hn : 3 ≤ n) :
    ¬ ∃ w : Fin 4 → Copy n → ℕ, (∀ j, Full (w j)) ∧
      ∀ e, (∑ j, w j e) ≤ 2 + initial n e := by
  rintro ⟨w,hf,hw⟩
  exact (by decide : ¬ 8 ∣ (4 : ℕ)) (denominator hn hn w hf
    (fun e => Nat.mul_le_mul_left 4 (hw e)))

#print axioms denominator
#print axioms no_four

end
end Petersen.Repair
