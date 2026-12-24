import PairSwitch
import CycleMidpoint.Blocks

/-!
# The cost of an even change through the comparison

At a turn, only one pair keeps its agreement. The ordinary test
can select it as the mark. The two arms then have different colors
with probability two thirds. The repair can omit an edge of each
color on the even set.
Only positive coefficients on changed pairs can then increase the cost.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {e f : E} {r : Fin 4 → E}
    {s : Fin 4} {w : E → ℝ} {C : V → (E → Bool) → ℝ} {K : Finset E}
    {δ l : ℝ} {Y : E → Bool}

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem even_spans (h : EvenState g K) (q : E) : Spans g (K.erase q) K := by
  intro a ha i hi
  have hz := h (fun v => if a v then 1 else 0)
  by_cases he : i = q
  · subst q
    rw [sum_eq_single_of_mem i hi] at hz
    · revert hz
      generalize a (g i).1 = b
      generalize a (g i).2 = c
      cases b <;> cases c <;> decide
    intro d hd hn
    rw [ha d (mem_erase.mpr ⟨hn,hd⟩)]
    exact (show ∀ x : ZMod 2, x+x=0 by decide) _
  exact ha i (mem_erase.mpr ⟨he,hi⟩)

omit [Fintype V] [DecidableEq V] in
/-- An even set can omit one edge of each color. A second omission
is possible whenever a specified pair has different colors.
The same repairs work in either orientation. -/
theorem opposite_omissions {a d q : E} (ha : a ∈ K) (hd : d ∈ K) (hq : q ∈ K)
    (he : EvenState g K) (hK : ∀ e ∈ K, Y e = true)
    {L : ℝ} (hd' : d ≠ a → L ≤ w d) (hq' : q ≠ a → L ≤ w q) (y : E → Bool) :
    ∃ T ⊆ K, (∀ z : E → Bool, (z = y ∨ z = fun e => y e ^^ Y e) →
      ∀ b, Spans g (T ∪ (color z b ∩ K)) K) ∧
        (∑ e ∈ T, w e) + diff (y d) (y q) * L ≤ ∑ e ∈ K.erase a, w e := by
  by_cases h : y d = y q
  · refine ⟨K.erase a,erase_subset _ _,fun _ _ _ f hf =>
      even_spans he a f (fun i hi => hf i (mem_union_left _ hi)),by simp [diff,h]⟩
  obtain ⟨t,ht,ht',hw⟩ : ∃ t ∈ K, y a ≠ y t ∧ L ≤ w t := by
    by_cases hh : y a = y d
    · have hn := hh.symm ▸ h
      exact ⟨q,hq,hn,hq' (fun he => hn (congrArg y he.symm))⟩
    exact ⟨d,hd,hh,hd' (fun he => hh (congrArg y he.symm))⟩
  have hta : t ∈ K.erase a := mem_erase.mpr ⟨fun he => ht' (congrArg y he.symm),ht⟩
  refine ⟨(K.erase a).erase t,(erase_subset _ _).trans (erase_subset _ _),?_,?_⟩
  · intro z hz b f hf
    have hn : z a ≠ z t := by
      rcases hz with rfl|rfl
      · exact ht'
      simpa [hK a ha,hK t ht] using ht'
    by_cases hb : z t = b
    · apply even_spans he a f
      intro i hi
      apply hf
      by_cases ht' : i = t
      · subst i
        exact mem_union_right _ (mem_inter.mpr ⟨by simp [color,hb],ht⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨ht',hi⟩)
    have hb' : z a = b := (show ∀ x y b : Bool, x ≠ y → y ≠ b → x = b by decide) _ _ _ hn hb
    apply even_spans he t f
    intro i hi
    apply hf
    by_cases ha' : i = a
    · subst i
      exact mem_union_right _ (mem_inter.mpr ⟨by simp [color,hb'],ha⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hi).1,
      mem_erase.mpr ⟨ha',(mem_erase.mp hi).2⟩⟩)
  simp only [diff,if_neg h,one_mul]
  linarith only [add_sum_erase _ w hta,hw]

/-- The two price tests use the same distribution. The price L
is a lower bound on the second edge that the repair can omit
when the colors at the specified turn differ. -/
theorem TestFloor.switch_prices
    (h : TestFloor g u r s w (fun d => (∑ v, C v d) +
      l * (2 - 3 * diff (d e) (d f))) δ)
    (P : PairCharges g u C) (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hY : Parity g Y) (hcol : color Y true = K)
    (hm : ∀ v, ∃ m : Fin 3, ∀ j, j ≠ m → Y (P.d v 0) = Y (P.d v j.succ) → P.a v j ≤ 0)
    (hef : Y e ≠ Y f) {a : E} (ha : a ∈ K) {L : ℝ}
    (hL : L = 0 ∨ ∃ v d q b, d ∈ star g v ∧ q ∈ star g v ∧ b ∈ star g v ∧
      d ≠ q ∧ d ∈ K ∧ q ∈ K ∧ b ∉ K ∧ (d ≠ a → L ≤ w d) ∧ (q ≠ a → L ≤ w q)) :
    (δ + 2/3 * |w a - L| ≤ 10/3 * ((∑ d ∈ K.erase a, w d) - L) +
      ∑ v, ∑ j : Fin 3, if Y (P.d v 0) = Y (P.d v j.succ) then 0 else max 0 (P.a v j)) ∧
    6 * δ + 3 * |w a - L| ≤ 15 * ((∑ d ∈ K.erase a, w d) - L) +
      (∑ v, (C v (fun _ => false) - C v Y)) + 3 * l := by
  obtain ⟨J,hJ,p,y,F,b,hc,hturn⟩ := P.affordable hp hg hr hi s hm
  have hon (d) (hd : d ∈ K) : Y d = true := (mem_filter.mp (hcol.symm ▸ hd : d ∈ color Y true)).2
  have ho (d) (hd : d ∉ K) : Y d = false := by simpa [← hcol,color] using hd
  have heven := even_color hY hg true
  rw [hcol] at heven
  obtain ⟨d,q,hd,hq,hd',hq',hs⟩ : ∃ d q, d ∈ K ∧ q ∈ K ∧
      (d ≠ a → L ≤ w d) ∧ (q ≠ a → L ≤ w q) ∧ (L = 0 ∨ (d ≠ q ∧ sep p y d q = 2/3)) := by
    rcases hL with hL|⟨v,d,q,c,hd,hq,hb,hne,hdK,hqK,hbK,hd',hq'⟩
    · exact ⟨a,a,ha,ha,fun h => (h rfl).elim,fun h => (h rfl).elim,.inl hL⟩
    have hv : v ≠ u := by
      rintro rfl
      simp [star,(hK d hdK).1,(hK d hdK).2] at hd
    obtain ⟨k,_,hk,hiff⟩ := turn_ports (P.inj v) (P.star_eq v) hY hd hq hb hne
      (hon _ hdK) (hon _ hqK) (ho _ hbK)
    refine ⟨d,q,hdK,hqK,hd',hq',.inr ⟨hne,Eq.trans ?_ (hturn v hv k hk)⟩⟩
    unfold sep rate
    refine sum_congr rfl fun i _ => ?_
    simp only [diff,hiff _ (b.even i)]
  obtain ⟨z,hz,hz',hdz,hqz,hsep⟩ : ∃ z ∈ K, max (w a) L ≤ w z ∧
      (d ≠ z → min (w a) L ≤ w d) ∧ (q ≠ z → min (w a) L ≤ w q) ∧
      sep p y d q * min (w a) L = 2/3 * min (w a) L := by
    rcases hs with rfl|⟨hn,hs⟩
    · exact ⟨a,ha,max_le le_rfl (h.nonneg _),fun hn => (min_le_right _ _).trans (hd' hn),
        fun hn => (min_le_right _ _).trans (hq' hn),by rw [min_eq_right (h.nonneg a)]; ring⟩
    have hw {j : E} (hj : j ≠ a → L ≤ w j) : min (w a) L ≤ w j := by
      by_cases h : j = a
      · rw [h]; exact min_le_left _ _
      exact (min_le_right _ _).trans (hj h)
    suffices ∃ z ∈ K, max (w a) L ≤ w z by
      obtain ⟨z,hz,hz'⟩ := this
      exact ⟨z,hz,hz',fun _ => hw hd',fun _ => hw hq',by rw [hs]⟩
    rcases le_total L (w a) with hh|hh
    · exact ⟨a,ha,max_le le_rfl hh⟩
    rw [max_eq_right hh]
    by_cases he : d = a
    · exact ⟨q,hq,hq' (he ▸ hn.symm)⟩
    exact ⟨d,hd,hd' he⟩
  choose T ht hspan hw using fun i => opposite_omissions hz hd hq heven hon hdz hqz (y i)
  have hpay := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hw i) (b.mass.1 i)
  simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul,b.mass.2,one_mul] at hpay
  unfold sep rate at hsep
  have hsave : 6 * (∑ i, p i * ∑ d ∈ T i, w d) + |w a - L| + 5 * L ≤
      6 * (∑ d ∈ K.erase a, w d) + w a := by
    rcases le_total L (w a) with hle|hle
    · rw [max_eq_left hle] at hz'
      rw [min_eq_right hle] at hsep hpay
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [hz',hpay,hsep,add_sum_erase K w ha,add_sum_erase K w hz]
    rw [max_eq_right hle] at hz'
    rw [min_eq_left hle] at hsep hpay
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith only [hz',hpay,hsep,add_sum_erase K w ha,add_sum_erase K w hz]
  constructor
  · have hex (i) : ∃ z : E → Bool, (z = y i ∨ z = fun d => y i d ^^ Y d) ∧ z e ≠ z f := by
      by_cases he : y i e = y i f
      · exact ⟨_,.inr rfl,by simpa [he] using hef⟩
      exact ⟨_,.inl rfl,he⟩
    choose z hz hne using hex
    have hh := h.switch_cost b P hi hK hY ho hc hz ht (fun i => hspan i _ (.inr rfl))
      ht (fun i => hspan i _ (hz i))
    have hu (i) : P.changed Y (z i) ≤
        ∑ v, ∑ j : Fin 3, if Y (P.d v 0) = Y (P.d v j.succ) then 0 else max 0 (P.a v j) := by
      refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
      split
      · exact le_rfl
      split
      · exact le_max_right _ _
      exact le_max_left _ _
    have hcharge := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hu i) (b.mass.1 i)
    rw [← sum_mul,b.mass.2,one_mul] at hcharge
    simp only [if_neg hef,if_neg (hne _),add_zero,mul_add,sum_add_distrib] at hh
    linarith only [hh,hsave,hcharge,add_sum_erase K w ha]
  let c z := (∑ v, C v z) + l * (2 - 3 * diff (z e) (z f))
  let z (i) (d) := y i d ^^ Y d
  have hor (i d) (hd : d ∉ K) : z i d = y i d := by simp [z,ho d hd]
  have hnew := h.rebuild b hi hK (z := z) (fun i => (b.even i).xor hY)
    hor ht (fun i => hspan i _ (.inr rfl))
  have he (i) : 3 * (c (y i) + c (z i)) =
      6 * P.retained Y (y i) + ((∑ v, (C v (fun _ => false) - C v Y)) + 3 * l) := by
    have hb : diff (y i e) (y i f) + diff (y i e ^^ Y e) (y i f ^^ Y f) = 1 := by
      revert hef
      generalize y i e = w
      generalize y i f = x
      generalize Y e = u
      generalize Y f = v
      cases w <;> cases x <;> cases u <;> cases v <;> norm_num [diff]
    unfold c z
    linarith only [P.two_prices hY (b.even i),congrArg (l * ·) hb]
  have hsum := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ => congrArg (p i * ·) (he i)
  simp only [mul_add,sum_add_distrib,mul_left_comm (p _) (3:ℝ),mul_left_comm (p _) (6:ℝ),
    ← mul_sum,← sum_mul,b.mass.2,one_mul] at hsum
  unfold c at hsum
  linarith only [hc,h.charge_gap b,hnew,hsum,hsave,add_sum_erase K w ha]

#print axioms opposite_omissions
#print axioms TestFloor.switch_prices

end
end RailBridge.Paired
