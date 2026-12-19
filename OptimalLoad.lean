import IntegralLoads
import Mathlib.Order.WellFoundedSet

/-!
# A finite list attains the best average load

Record the integer budget, the multiplicities of the rows and the slack.
Dickson's lemma gives finitely many minimal records. Subtraction of a smaller
record separates a list into two parts. One minimal record has the best average.
-/

namespace RailBridge

open Finset

variable {J E : Type} [Fintype J] [Fintype E]

private theorem row_order (I : Type) [Fintype I] : WellQuasiOrderedLE (I → ℕ) := by
  constructor
  intro f
  obtain ⟨g,hg⟩ := (Pi.isPWO (Set.univ : Set (I → ℕ))).exists_monotone_subseq
    (f := f) (fun _ => Set.mem_univ _)
  exact ⟨g 0, g 1, g.strictMono (by decide), hg (by decide : (0 : ℕ) ≤ 1)⟩

private theorem count_rows {m : ℕ} (f : Fin m → J) :
    ∃ w : J → ℕ, ∑ j, w j = m ∧
      ∀ a : J → ℕ, ∑ j, w j * a j = ∑ i, a (f i) := by
  classical
  let w := fun j => (univ.filter fun i => f i = j).card
  have ha (a : J → ℕ) : ∑ j, w j * a j = ∑ i, a (f i) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
      (fun _ _ => mem_univ _) (fun i => a (f i))]
    refine sum_congr rfl fun j _ => ?_
    simp only [w, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => congrArg a (mem_filter.mp hi).2.symm
  exact ⟨w, by simpa using ha (fun _ => 1), ha⟩

/-- Some finite list has the minimum ratio of budget to length.
The set of resources can include resources with zero capacity. -/
theorem optimal_load (L : J → E → ℕ) (D : E → ℕ)
    {m₀ b₀ : ℕ} (hm : 0 < m₀)
    (h : ∃ f : Fin m₀ → J, ∀ e, (∑ i, L (f i) e) ≤ b₀ * D e) :
    ∃ q p : ℕ, 0 < q ∧ (∃ f : Fin q → J, ∀ e, (∑ i, L (f i) e) ≤ p * D e) ∧
      ∀ {m b : ℕ}, (∃ f : Fin m → J, ∀ e, (∑ i, L (f i) e) ≤ b * D e) →
        p * m ≤ q * b := by
  classical
  letI : WellQuasiOrderedLE ℕ := wellQuasiOrderedLE_iff_wellFoundedLT.mpr inferInstance
  letI := row_order E
  letI := row_order J
  let X := ℕ × (J → ℕ) × (E → ℕ)
  let length := fun z : X => ∑ j, z.2.1 j
  let S : Set X := {z | 0 < length z ∧
    ∀ e, (∑ j, z.2.1 j * L j e) + z.2.2 e = z.1 * D e}
  have encode {m b : ℕ} (hm' : 0 < m)
      (hf : ∃ f : Fin m → J, ∀ e, (∑ i, L (f i) e) ≤ b * D e) :
      ∃ z ∈ S, length z = m ∧ z.1 = b := by
    obtain ⟨f,hf⟩ := hf
    obtain ⟨w,hw,ha⟩ := count_rows f
    refine ⟨(b,w,fun e => b * D e - ∑ i, L (f i) e), ⟨?_, ?_⟩, hw, rfl⟩
    · exact hw.symm ▸ hm'
    intro e
    dsimp
    rw [ha (fun j => L j e), Nat.add_sub_of_le (hf e)]
  let T : Set X := {z | z ∈ S ∧ ∀ a ∈ S, ¬a < z}
  have hfin : T.Finite := WellQuasiOrderedLE.finite_of_isAntichain
    (show IsAntichain (· ≤ ·) T from
      fun _ ha _ hb hne hab => hb.2 _ ha.1 (lt_of_le_of_ne hab hne))
  obtain ⟨u,hu,_⟩ := encode hm h
  obtain ⟨v,hv,hmin⟩ := wellFounded_lt.has_min S ⟨u,hu⟩
  have ht : hfin.toFinset.Nonempty := ⟨v,hfin.mem_toFinset.mpr ⟨hv,hmin⟩⟩
  obtain ⟨z,hz,hbest⟩ := hfin.toFinset.exists_min_image
    (fun a => (a.1 : ℝ) / length a) ht
  have hzs := (hfin.mem_toFinset.mp hz).1
  refine ⟨length z,z.1,hzs.1,?_,?_⟩
  · let f : Fin (length z) ≃ (Σ j, Fin (z.2.1 j)) :=
      Fintype.equivOfCardEq (by simp [length, Fintype.card_sigma])
    refine ⟨fun i => (f i).1, fun e => ?_⟩
    rw [f.sum_comp (fun v => L v.1 e), Fintype.sum_sigma]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.le.intro (hzs.2 e)
  intro m b hf
  by_cases hm' : m = 0
  · simp [hm']
  obtain ⟨a,ha,rfl,rfl⟩ := encode (Nat.pos_of_ne_zero hm') hf
  clear hf hm'
  have wf : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
  induction a using wf.induction with
  | h a ih =>
    by_cases hmin' : a ∈ T
    · have hratio := (div_le_div_iff₀
        (show (0 : ℝ) < length z by exact_mod_cast hzs.1)
        (show (0 : ℝ) < length a by exact_mod_cast ha.1)).mp
        (hbest a (hfin.mem_toFinset.mpr hmin'))
      rw [mul_comm (a.1 : ℝ)] at hratio
      exact_mod_cast hratio
    obtain ⟨s,hs,hsa⟩ : ∃ s ∈ S, s < a := by
      by_contra! hno
      exact hmin' ⟨ha,fun s hs => hno s hs⟩
    let t : X := (a.1 - s.1, fun j => a.2.1 j - s.2.1 j, fun e => a.2.2 e - s.2.2 e)
    have htadd : t + s = a :=
      Prod.ext (Nat.sub_add_cancel hsa.le.1) (Prod.ext
        (funext fun j => Nat.sub_add_cancel (hsa.le.2.1 j))
        (funext fun e => Nat.sub_add_cancel (hsa.le.2.2 e)))
    have hlen : length t + length s = length a := by
      conv => rhs; rw [← htadd]
      change (∑ j, t.2.1 j) + ∑ j, s.2.1 j = ∑ j, (t.2.1 j + s.2.1 j)
      rw [sum_add_distrib]
    have hbud : t.1 + s.1 = a.1 := congrArg Prod.fst htadd
    have hsle := ih s hsa hs
    have htle : z.1 * length t ≤ length z * t.1 := by
      by_cases ht0 : length t = 0
      · simp [ht0]
      have hta : t < a := by
        apply lt_of_le_of_ne (show t ≤ a from ⟨Nat.sub_le _ _,
          fun _ => Nat.sub_le _ _, fun _ => Nat.sub_le _ _⟩)
        intro heq
        have := hs.1
        rw [heq] at hlen
        omega
      apply ih t hta
      refine ⟨Nat.pos_of_ne_zero ht0, fun e => ?_⟩
      have htotal := ha.2 e
      rw [← htadd] at htotal
      change (∑ j, (t.2.1 j + s.2.1 j) * L j e) + (t.2.2 e + s.2.2 e) =
        (t.1 + s.1) * D e at htotal
      simp only [add_mul, sum_add_distrib] at htotal
      have := hs.2 e
      omega
    rw [← hlen, ← hbud, mul_add, mul_add]
    exact Nat.add_le_add htle hsle

end RailBridge
