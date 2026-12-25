import PairSwitch

/-!
# One comparison and one additional pair

Two independent even changes permit a choice of three rows.
First choose an origin with equal colors on each of the two targets.
Use the other three combinations of the changes.
A changed pair then has separation probability two thirds or one third.
Each target has probability two thirds.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t : V} {e f : E} {r : Fin 4 → E}
    {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ} {K T : Finset E}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ l : ℝ}
    {Y Z y : E → Bool}

omit [Fintype V] [DecidableEq E] in
private theorem align_pair (hy : Parity g y) (hY : Parity g Y) (hef : Y e ≠ Y f) :
    ∃ z, Parity g z ∧ z e = z f ∧ (∀ d, Y d = false → z d = y d) ∧
      ∀ a b, Y a = Y b → diff (z a) (z b) = diff (y a) (y b) := by
  by_cases he : y e = y f
  · exact ⟨y,hy,he,fun _ _ => rfl,fun _ _ _ => rfl⟩
  refine ⟨_,hy.xor hY,?_,fun d hd => by simp [hd],fun a b h => by simp [h,diff]⟩
  exact (show ∀ a b c d : Bool, a ≠ b → c ≠ d → (a ^^ c) = (b ^^ d) by decide) _ _ _ _ he hef

private theorem sum_bits (a b c d i j : Bool) :
    (2 - 3 * diff (a ^^ c) (b ^^ d)) + (2 - 3 * diff (a ^^ i) (b ^^ j)) +
        (2 - 3 * diff ((a ^^ c) ^^ i) ((b ^^ d) ^^ j)) =
      if (c,i) = (d,j) then 3 * (2 - 3 * diff a b) else 3 * diff a b := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases i <;> cases j <;> norm_num [diff]

private theorem PairCharges.two_switch_bound (P : PairCharges g u C)
    (hy : Parity g y) (hY : Parity g Y) (hZ : Parity g Z)
    {B : Finset V} {m : V → Fin 3}
    (hc : ∀ v j, 0 < P.a v j →
      (Y (P.d v 0), Z (P.d v 0)) ≠ (Y (P.d v j.succ), Z (P.d v j.succ)) →
      y (P.d v 0) = y (P.d v j.succ) ∨ v ∈ B ∧ j = m v) :
    (∑ v, C v (fun d => y d ^^ Y d)) + (∑ v, C v (fun d => y d ^^ Z d)) +
      (∑ v, C v (fun d => (y d ^^ Y d) ^^ Z d)) ≤
      3 * (P.retained (fun d => (Y d,Z d)) y + ∑ v ∈ B, max 0 (P.a v (m v))) := by
  have hex : (∑ v ∈ B, max 0 (P.a v (m v))) =
      ∑ v, ∑ j : Fin 3, if v ∈ B ∧ j = m v then max 0 (P.a v j) else 0 := by
    rw [← univ_inter B,← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ B <;> simp [hv]
  rw [hex]
  simp only [retained,P.read _ _ (hy.xor hY),P.read _ _ (hy.xor hZ),
    P.read _ _ ((hy.xor hY).xor hZ),← sum_add_distrib,mul_sum]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  have h0 : (0:ℝ) ≤ (if v ∈ B ∧ j = m v then max 0 (P.a v j) else 0) := by
    split; exact le_max_left _ _; exact le_rfl
  rw [← mul_add,← mul_add,sum_bits]
  split
  · linarith only [h0]
  next h =>
    rw [zero_add]
    rcases le_or_gt (P.a v j) 0 with ha|ha
    · exact (mul_nonpos_of_nonpos_of_nonneg ha
        (by unfold diff; split <;> norm_num)).trans (mul_nonneg (by norm_num) h0)
    rcases hc v j ha h with he|he
    · rw [show diff (y (P.d v 0)) (y (P.d v j.succ)) = 0 by simp [diff,he],mul_zero,mul_zero]
      exact mul_nonneg (by norm_num) h0
    rw [if_pos he,max_eq_right ha.le]
    unfold diff
    split <;> linarith only [ha]

/-- If the two changes have independent effects on the targets,
the repairs and the positive marks in B must pay for the gap.
The other marks keep their agreement bit. -/
theorem BalancedTest.independent_switches
    (h : BalancedTest g u r s w (fun d => (∑ v, C v d) + l * (2 - 3 * diff (d e) (d f))) ρ p x H)
    (P : PairCharges g u C) (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hY : Parity g Y) (hZ : Parity g Z) (ho : ∀ d, d ∉ K → Y d = false ∧ Z d = false)
    (hc : Y e ≠ Y f) (hc' : Z e = Z f) {k : Fin 3} (ht : Z (P.d t 0) ≠ Z (P.d t k.succ))
    {m : V → Fin 3} (hm : ∀ v j, j ≠ m v → (v,j) ≠ (t,k) → P.a v j ≤ 0)
    {B : Finset V} (hfix : ∀ v, v ∉ B →
      (Y (P.d v 0),Z (P.d v 0)) = (Y (P.d v (m v).succ),Z (P.d v (m v).succ)))
    (hT : T ⊆ K) (hspan : Spans g T K) :
    6 * ρ - 1 + (∑ d ∈ K, w d) ≤ 6 * (∑ d ∈ T, w d) + ∑ v ∈ B, max 0 (P.a v (m v)) := by
  let D (d) := (Y d,Z d)
  have hm' (v) : ∃ m : Fin 3, ∀ j, j ≠ m → D (P.d v 0) = D (P.d v j.succ) → P.a v j ≤ 0 := by
    refine ⟨m v,fun j hj he => hm v j hj ?_⟩
    rintro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ht (congrArg Prod.snd he)
  obtain ⟨J,hJ,a,x,F,b,hret,_⟩ := P.affordable hp hg hr hi s hm'
  have hbase (i) : ∃ z, Parity g z ∧ z e = z f ∧ z (P.d t 0) = z (P.d t k.succ) ∧
      (∀ d, d ∉ K → z d = x i d) ∧ P.retained D z = P.retained D (x i) := by
    obtain ⟨q,hq,hq',hqo,hqd⟩ := align_pair (b.even i) hY hc
    obtain ⟨z,hz,hz',hzo,hzd⟩ := align_pair hq hZ ht
    have heq : z e = z f := by
      have hh := hzd e f hc'
      simpa [diff,hq'] using hh
    refine ⟨z,hz,heq,hz',fun d hd => (hzo _ (ho _ hd).2).trans (hqo _ (ho _ hd).1),?_⟩
    refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
    split
    next he => rw [hzd _ _ (congrArg Prod.snd he),hqd _ _ (congrArg Prod.fst he)]
    rfl
  choose z hz hze hzt hzo hzD using hbase
  let c (y : E → Bool) := (∑ v, C v y) + l * (2 - 3 * diff (y e) (y f))
  have hrow (i) : c (fun d => z i d ^^ Y d) + c (fun d => z i d ^^ Z d) +
      c (fun d => (z i d ^^ Y d) ^^ Z d) ≤
        3 * (P.retained D (x i) + ∑ v ∈ B, max 0 (P.a v (m v))) := by
    have hprice := P.two_switch_bound (hz i) hY hZ (B := B) (m := m) (by
      intro v j hpos hneq
      by_cases hej : (v,j) = (t,k)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hej
        exact .inl (hzt i)
      have hj := by_contra fun hn => (not_lt.mpr (hm v j hn hej)) hpos
      subst j
      exact .inr ⟨by_contra fun hv => hneq (hfix v hv),rfl⟩)
    have hb := sum_bits (z i e) (z i f) (Y e) (Y f) (Z e) (Z f)
    rw [if_neg (fun h => hc (congrArg Prod.fst h)),show diff (z i e) (z i f) = 0 by
      simp [diff,hze i],mul_zero] at hb
    rw [← hzD]
    unfold c D
    linarith only [hprice,congrArg (l * ·) hb]
  have hbill (y : J → E → Bool) (hy : ∀ i, Parity g (y i))
      (hout : ∀ i d, d ∉ K → y i d = x i d) :
      6 * ρ - 1 + (∑ d ∈ K, w d) ≤ 6 * (∑ d ∈ T, w d) + ∑ i, a i * c (y i) := by
    have hh := h.floor.rebuild b hi hK hy hout (T := fun _ => T) (fun _ => hT)
      (fun _ _ _ hb => hspan _ fun d hd => hb d (mem_union_left _ hd))
    rwa [← sum_mul,b.mass.2,one_mul] at hh
  have h1 := hbill _ (fun i => (hz i).xor hY) (fun i d hd => by simp [hzo i d hd,(ho d hd).1])
  have h2 := hbill _ (fun i => (hz i).xor hZ) (fun i d hd => by simp [hzo i d hd,(ho d hd).2])
  have h3 := hbill _ (fun i => ((hz i).xor hY).xor hZ)
    (fun i d hd => by simp [hzo i d hd,(ho d hd).1,(ho d hd).2])
  have hh := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hrow i) (b.mass.1 i)
  simp only [mul_add,sum_add_distrib,mul_left_comm (a _) (3:ℝ),← mul_sum,← sum_mul,
    b.mass.2,one_mul] at hh
  linarith only [h1,h2,h3,hh,hret]

#print axioms BalancedTest.independent_switches

end
end RailBridge.Paired
