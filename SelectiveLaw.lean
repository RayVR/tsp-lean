import SelectiveRates
import CriticalComparison
import PairCharges

/-!
# Select a matching under all ordinary vertex prices

The choice can depend on the initial coloring and its repair.
Each choice has the required root masses. The new row can have
a different root state from the initial row.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {r : Fin 4 → E} {f : E} {C : V → (E → Bool) → ℝ}

omit [Fintype V] in
theorem PairCharges.mean {J : Type} [Fintype J] {p : J → ℝ} {y : J → E → Bool}
    (P : PairCharges g u C) (hp : p ∈ stdSimplex ℝ J) (hy : ∀ i, Parity g (y i))
    (v : V) : (∑ i, p i * C v (y i)) =
      ∑ j, P.a v j * (2 - 3 * sep p y (P.d v 0) (P.d v j.succ)) := by
  simp only [fun i => P.read v (y i) (hy i),mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [sep,rate,mul_left_comm (p _) (P.a v j),← mul_sum,mul_sub,
    mul_left_comm (p _) (3:ℝ),sum_sub_distrib,← sum_mul,hp.2,one_mul]

omit [Fintype V] in
theorem pair_mean_nonpos {J : Type} [Fintype J] {p : J → ℝ} {y : J → E → Bool}
    (P : PairCharges g u C) (hp : p ∈ stdSimplex ℝ J) (hy : ∀ i, Parity g (y i))
    (v : V) (h : ∀ j : Fin 3, sep p y (P.d v 0) (P.d v j.succ) ≤ 2/3 ∧
      (0 < P.a v j → sep p y (P.d v 0) (P.d v j.succ) = 2/3)) :
    (∑ i, p i * C v (y i)) ≤ 0 := by
  rw [PairCharges.mean P hp hy]
  refine sum_nonpos fun j _ => ?_
  rcases le_or_gt (P.a v j) 0 with hj|hj
  · exact mul_nonpos_of_nonpos_of_nonneg hj (by linarith [(h j).1])
  rw [(h j).2 hj]
  norm_num

omit [Fintype V] in
/-- Convert edge counts to one distribution. A marked pair has
exact separation, and an omitted edge has constant color. -/
theorem PairCharges.law_on_sets (P : PairCharges g u C)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (s : Fin 4) {m : V → Fin 3} {M : V → Finset E}
    (hm₀ : s ≠ 0 → M u = {r 0,r s})
    (hm₁ : ∀ v, v ≠ u → M v = {P.d v 0,P.d v (m v).succ})
    {D S : Finset E}
    (hd₀ : (star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
      (s ≠ 0 ∧ (star g u ∩ D).card = 2 ∧ r 0 ∉ D))
    (hsu : Disjoint S (star g u))
    {q : ℕ} (hq : 0 < q) {X : Fin (3*q) → Finset E}
    (hrows : (∀ i, EvenState g (X i)) ∧
      (∀ a, (∑ i, if a ∈ X i then 1 else 0 : ℕ) =
        q * (if a ∈ D then 0 else if a ∈ S then 1 else 2)) ∧
      (∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0 : ℕ) = 2*q) ∧
      ∀ v, ∀ B ⊆ star g v, B.card = 2 →
        (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) ≤ 2*q) :
    ∃ (p : Fin (3*q) → ℝ) (y : Fin (3*q) → E → Bool),
      ((∀ i e, y i e = true ↔ e ∈ X i) ∧ (∀ i, p i = (3 * (q:ℝ))⁻¹)) ∧
      p ∈ stdSimplex ℝ (Fin (3*q)) ∧ (∀ i, Parity g (y i)) ∧
      RootMass s p (fun i => cutState (y i ∘ r)) ∧
      (∀ v (a : Fin 3), sep p y (P.d v 0) (P.d v a.succ) ≤ 2/3 ∧
        (v ≠ u → a = m v → sep p y (P.d v 0) (P.d v a.succ) = 2/3)) ∧
      (∀ d ∈ D, ∀ i, y i d = false) ∧
      ∀ a, (∑ i, if y i a then p i else 0) =
        if a ∈ D then 0 else if a ∈ S then 1/3 else 2/3 := by
  have hr' (i) : r i ∈ star g u := hi ▸ mem_image_of_mem r (mem_univ i)
  have hne (v) (a : Fin 3) := (P.inj v).ne (Fin.succ_ne_zero a).symm
  obtain ⟨hX,hfreq,hmark,hpair⟩ := hrows
  let y (i : Fin (3*q)) (a : E) := decide (a ∈ X i)
  let p (_ : Fin (3*q)) := (3 * (q:ℝ))⁻¹
  have hp : p ∈ stdSimplex ℝ (Fin (3*q)) := by
    refine ⟨fun _ => by unfold p; positivity,?_⟩
    unfold p
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have hbit (i a) : (y i a).toNat = if a ∈ X i then 1 else 0 := by
    by_cases h : a ∈ X i <;> simp [y,h]
  have he (i) : Parity g (y i) := by
    intro t
    have hh := CycleMidpoint.degree_even (hX i) t
    rw [inter_comm,← filter_mem_eq_inter,card_filter] at hh
    simpa only [hbit] using hh
  have hrate (a) : (∑ i, if y i a then p i else 0) =
      if a ∈ D then 0 else if a ∈ S then 1/3 else 2/3 := by
    have hh := congrArg (fun n : ℕ => (n:ℝ) * (3 * (q:ℝ))⁻¹) (hfreq a)
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Nat.cast_ofNat,sum_mul,ite_mul,one_mul,zero_mul] at hh
    simp only [p,y,decide_eq_true_eq]
    rw [hh]
    split_ifs <;> field_simp <;> ring
  refine ⟨p,y,⟨by simp [y],fun _ => rfl⟩,hp,he,?_,fun v a => ?_,fun d hd i => ?_,hrate⟩
  · obtain ⟨hs₀,hs₁⟩ := root_counts y r hr D s (by
        intro i
        have := he i u
        rwa [← hi,sum_image hr.injOn] at this) (by rwa [hi]) (by
        intro i
        simp only [hbit,hfreq,disjoint_right.mp hsu (hr' i),
          ite_false,mul_ite,ite_mul,mul_zero,zero_mul,mul_comm q]) (by
        intro hs
        have h := hmark u
        simp only [hm₀ hs,fun i => mark_count (X i) _ _ (hr.ne hs.symm)] at h
        exact h)
    exact counted_mass hq s _ ⟨hs₀,fun hs => ⟨(hs₁ hs).1,(hs₁ hs).2.1⟩⟩
  · have hd (i) : P.d v i ∈ star g v := P.star_eq v ▸ mem_image_of_mem _ (mem_univ i)
    let L : Finset E := {P.d v 0,P.d v a.succ}
    have hl' : L ⊆ star g v := by simp [L,insert_subset_iff,hd]
    have hh : sep p y (P.d v 0) (P.d v a.succ) =
        (3 * (q:ℝ))⁻¹ * ((∑ i, if Odd (X i ∩ L).card then 1 else 0 : ℕ) : ℝ) := by
      simp only [L,fun i => mark_count (X i) _ _ (hne v a),sep,rate,p,y,diff,
        Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,← mul_sum]
    have ht : (3 * (q:ℝ))⁻¹ * ((2*q:ℕ):ℝ) = 2/3 := by push_cast; field_simp; ring
    rw [hh,← ht]
    refine ⟨mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hpair v L hl' (card_pair (hne v a))))
      (by positivity),fun hv ha => ?_⟩
    rw [show L = M v by simp [L,hm₁ v hv,ha],hmark]
  · have hh := single_le_sum (s := univ) (f := fun l => if d ∈ X l then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp [hfreq,hd] at hh
    simpa [y] using hh

/-- One high frequency exclusion at each end of the omission suffices.
All comparison and vertex charges have nonpositive means. -/
theorem PairCharges.selective_law (P : PairCharges g u C)
    (hm : ∀ v, ∃ m : Fin 3, ∀ j, j ≠ m → P.a v j ≤ 0)
    (hg : Quartic g) (hl : ∀ a, (g a).1 ≠ (g a).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (s k : Fin 4) (hf : f ∉ star g u) :
    let d := if s = 0 then r k else f
    ∃ K : Finset E, K.card ≤ 2 ∧
      ∀ S : Finset E, Disjoint S K → Disjoint S (star g u) →
        (∀ v, (S.erase d ∩ star g v).card = 0 ∨ Odd (S.erase d ∩ star g v).card) →
        ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (y : J → E → Bool),
          p ∈ stdSimplex ℝ J ∧ (∀ i, Parity g (y i)) ∧
          RootMass s p (fun i => cutState (y i ∘ r)) ∧
          sep p y (r k) f = 2/3 ∧ (∀ v, (∑ i, p i * C v (y i)) ≤ 0) ∧
          ∀ a, (∑ i, if y i a then p i else 0) =
            if a = d then 0 else if a ∈ S then 1/3 else 2/3 := by
  intro d
  choose m hm using hm
  let j := if s = 0 then (1 : Fin 4) else s
  have hj : j ≠ 0 := by by_cases h : s = 0 <;> simp [j,h]
  let M (v : V) : Finset E :=
    if v = u then {r 0,r j} else {P.d v 0,P.d v (m v).succ}
  have hr' (i) : r i ∈ star g u := hi ▸ mem_image_of_mem r (mem_univ i)
  have hd (v i) : P.d v i ∈ star g v := P.star_eq v ▸ mem_image_of_mem _ (mem_univ i)
  have hne (v) (a : Fin 3) := (P.inj v).ne (Fin.succ_ne_zero a).symm
  have hM (v) : M v ⊆ star g v ∧ (M v).card = 2 := by
    by_cases hv : v = u
    · subst v
      simp [M,insert_subset_iff,hr',card_pair (hr.ne hj.symm)]
    simp [M,hv,insert_subset_iff,hd,card_pair (hne v _)]
  obtain ⟨K,hK,hkeep,hprotect⟩ := protect_mates hg hl hM u d f
  refine ⟨K,hK,fun S hsk hsu hS => ?_⟩
  have hgood (v B) (hb : B = M v ∨ B = star g v \ M v)
      (e) (he : e ∈ B) (he' : e ∈ ({d} : Finset E)) : ∃ a ∈ B, a ∉ ({d} : Finset E) ∧ a ∉ S := by
    rw [mem_singleton] at he'
    subst e
    have hB : B ⊆ star g v ∧ B.card = 2 := by
      rcases hb with rfl|rfl
      · exact hM v
      exact ⟨sdiff_subset,by rw [card_sdiff (hM v).1,hg.degree,(hM v).2]⟩
    by_cases hv : v = u
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (B.erase d).card by
        rw [card_erase_of_mem he,hB.2]; decide)
      exact ⟨a,(mem_erase.mp ha).2,mt mem_singleton.mp (mem_erase.mp ha).1,
        disjoint_right.mp hsu (hv ▸ hB.1 (mem_erase.mp ha).2)⟩
    obtain ⟨a,ha,heq⟩ := hprotect v hv B hb he
    have had : a ≠ d := by intro h; have hh := hB.2; simp [heq,h] at hh
    exact ⟨a,by simp [heq],mt mem_singleton.mp had,disjoint_right.mp hsk ha⟩
  obtain ⟨q,hq,X,hrows⟩ := selective_rates hg hl h6 hn hM (by simp)
    (by simpa only [sdiff_singleton_eq_erase] using hS) hgood
  obtain ⟨p,y,_,hp,he,hroot,hsep,hzero',hrate⟩ := P.law_on_sets hr hi s
    (m := m) (M := M) (fun hs => by simp [M,j,hs]) (fun v hv => by simp [M,hv])
    (D := {d}) (.inl (by by_cases hs : s = 0 <;> simp [d,hs,hf,hr'])) hsu hq hrows
  simp only [mem_singleton] at hrate
  have hzero := hzero' d (mem_singleton_self _)
  refine ⟨_,inferInstance,p,y,hp,he,hroot,?_,fun v => ?_,hrate⟩
  · have hrf : r k ≠ f := fun h => hf (h ▸ hr' k)
    by_cases hs : s = 0
    · have hnS := disjoint_right.mp hsk (hkeep (by simpa [d,hs] using hr' k))
      simp only [d,hs,ite_true] at hzero
      refine Eq.trans ?_ ((hrate f).trans (by simp [d,hs,hrf.symm,hnS]))
      unfold sep rate
      exact sum_congr rfl fun i _ => by cases hh : y i f <;> simp [diff,hh,hzero]
    simp only [d,hs,ite_false] at hzero
    refine Eq.trans ?_ ((hrate (r k)).trans (by
      simp [d,hs,hrf,disjoint_right.mp hsu (hr' k)]))
    unfold sep rate
    exact sum_congr rfl fun i _ => by cases hh : y i (r k) <;> simp [diff,hh,hzero]
  · apply pair_mean_nonpos P hp he
    intro a
    refine ⟨(hsep v a).1,fun hpos => ?_⟩
    have hv : v ≠ u := by intro h; simp [h,P.root] at hpos
    have ha : a = m v := by_contra fun h => not_le_of_gt hpos (hm v a h)
    exact (hsep v a).2 hv ha

#print axioms PairCharges.selective_law
end
end RailBridge.Paired
