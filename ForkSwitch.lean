import ForkTests
import ThreeMarks

/-!
# Separate two edges by an even change of colors

A set of interior edges can be free in the first test.
Restore a fixed forest in the repair. Either of two edges at one vertex
must complete the connections. The cheaper edge enters the repair only
when both edges have the same color.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {p q e f : E} {K F : Finset E}
    {w : E → ℝ} {C D : V → (E → Bool) → ℝ}

omit [Fintype V] in
/-- An arbitrary difference of the two charges is admissible.
The subtracted constant is the mean over the three splits. -/
theorem StarPrice.two_values (hg : Quartic g) (hp : p ∈ star g v) (hq : q ∈ star g v)
    (hn : p ≠ q) (a b : ℝ) :
    StarPrice (star g v) (fun x => (if x p = x q then a else b) - (a + 2*b)/3) := by
  obtain ⟨r,hr,hi,hrp,hrq⟩ := order_marks _ (hg.degree v) hp hq hn
  let c := (a + 2*b)/3
  refine ⟨r,hr,hi,![a-c,a-c,b-c,b-c],⟨?_,?_⟩,?_⟩
  · simp [c]
    linarith
  · intro i j hi0 hj0 hij
    have h : a-c + 2*(b-c) = 0 := by unfold c; ring
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta,Fin.mk_one,
      Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three] <;> first | contradiction | exact Or.inr h.le | exact Or.inl h.le
  intro x
  simp only [cutState,Function.comp_apply,hrp,hrq]
  split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem repair_spans (hp : p ∈ K) (hq : q ∈ K) (hs : F ⊆ K)
    (hp' : Spans g (insert p F) K) (hq' : Spans g (insert q F) K)
    (hw : ∀ d, 0 ≤ w d) (y : E → Bool) :
    ∃ T ⊆ K, (∀ b, Spans g (T ∪ (color y b ∩ K)) K) ∧
      ∑ d ∈ T, w d ≤ (∑ d ∈ F, w d) + if y p = y q then min (w p) (w q) else 0 := by
  by_cases he : y p = y q
  · obtain ⟨d,hd,ht,hc⟩ : ∃ d ∈ K, Spans g (insert d F) K ∧ w d = min (w p) (w q) := by
      rcases le_total (w p) (w q) with h | h
      · exact ⟨p,hp,hp',(min_eq_left h).symm⟩
      exact ⟨q,hq,hq',(min_eq_right h).symm⟩
    refine ⟨insert d F,insert_subset hd hs,fun b z hz => ht z (fun a ha =>
      hz a (mem_union_left _ ha)),?_⟩
    rw [if_pos he,← hc]
    by_cases hm : d ∈ F
    · rw [insert_eq_of_mem hm]
      exact le_add_of_nonneg_right (hw d)
    rw [sum_insert hm,add_comm]
  refine ⟨F,hs,fun b z hz => ?_,by simp [he]⟩
  have hf (d) (hd : d ∈ F) := hz d (mem_union_left _ hd)
  have hb : y p = b ∨ y q = b := by
    exact (show ∀ a c b : Bool, a ≠ c → a = b ∨ c = b by decide) _ _ _ he
  rcases hb with h|h
  · apply hp' z
    intro d hd
    rcases mem_insert.mp hd with rfl|h'
    · exact hz _ (mem_union_right _ (mem_inter.mpr ⟨by simp [color,h],hp⟩))
    exact hf _ h'
  apply hq' z
  intro d hd
  rcases mem_insert.mp hd with rfl|h'
  · exact hz _ (mem_union_right _ (mem_inter.mpr ⟨by simp [color,h],hq⟩))
  exact hf _ h'

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem edge_costs (K H : Finset E) (w : E → ℝ) :
    (∑ d ∈ H, if d ∈ K then 0 else w d) = ∑ d ∈ H \ K, w d := by
  rw [show H \ K = H.filter (· ∉ K) by ext; simp,sum_filter]
  simp only [ite_not]

omit [Fintype V] [DecidableEq V] in
theorem transfer_repair (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    {x y : E → Bool} {H T : Finset E} (hconn : ∀ b, Away g u (color x b ∪ H))
    (ho : ∀ d ∉ K, y d = x d) (ht : T ⊆ K) (hs : ∀ b, Spans g (T ∪ (color y b ∩ K)) K) :
    ∀ b, Away g u (color y b ∪ ((H \ K) ∪ T)) := by
  intro b z hz
  apply hconn b z
  intro d hd h₁ h₂
  by_cases hm : d ∈ K
  · refine hs b z (fun a ha => ?_) d hm
    rcases mem_union.mp ha with ha|ha
    · exact hz a (mem_union_right _ (mem_union_right _ ha))
        (hK a (ht ha)).1 (hK a (ht ha)).2
    exact hz a (mem_union_left _ (mem_inter.mp ha).1)
      (hK a (mem_inter.mp ha).2).1 (hK a (mem_inter.mp ha).2).2
  apply hz d _ h₁ h₂
  rcases mem_union.mp hd with ha|ha
  · exact mem_union_left _ (by simpa [color,ho d hm] using ha)
  exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨ha,hm⟩))

/-- Use the ordinary price property with zero prices on K. A change on K
separates e and f. It must preserve the agreement bit of p and q.
Either p or q completes the connections of F inside K. -/
theorem RootedPrices.separate (h : RootedPrices g u) (hg : Quartic g)
    (hw : ∀ d, 0 ≤ w d) (hD : ∀ t, StarPrice (star g t) (D t))
    (hu : D u = fun _ => 0) (hv : D v = fun _ => 0)
    (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hp : p ∈ K) (hq : q ∈ K) (hpv : p ∈ star g v) (hqv : q ∈ star g v)
    (hne : p ≠ q) (hs : F ⊆ K)
    (hp' : Spans g (insert p F) K) (hq' : Spans g (insert q F) K)
    {a b : ℝ}
    (hc : ∀ x, Parity g x → ∃ y, Parity g y ∧ (∀ d ∉ K, y d = x d) ∧
      y e ≠ y f ∧ (y p = y q ↔ x p = x q) ∧
      (∑ t, C t y) ≤ (∑ t, D t x) + if x p = x q then a else b)
    {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u) (s : Fin 4) :
    ∃ i x H, testRows g u r s i x H ∧ (∀ j, x j e ≠ x j f) ∧
      (∑ j, rowExcess w C (x j) (H j)) ≤
        a + 2*b + 18 * (∑ d ∈ F, w d) + 6 * min (w p) (w q) - 3 * ∑ d ∈ K, w d := by
  classical
  let W (d) := if d ∈ K then 0 else w d
  let A := a + 6 * min (w p) (w q)
  let Z (x : E → Bool) := (if x p = x q then A else b) - (A + 2*b)/3
  let G (t) := if t = v then Z else D t
  have hG (t) : StarPrice (star g t) (G t) := by
    by_cases he : t = v
    · subst t
      simpa only [G,if_true] using StarPrice.two_values hg hpv hqv hne A b
    simpa [G,he] using hD t
  have hout (d) (hd : d ∈ star g u) : d ∉ K := by
    intro h
    simp [star,(hK d h).1,(hK d h).2] at hd
  have huv : u ≠ v := by
    rintro rfl
    exact hout p hpv hp
  have h0 : G u = fun _ => 0 := by simp only [G,if_neg huv,hu]
  have hW (d) : 0 ≤ W d := by unfold W; split <;> first | exact le_rfl | exact hw d
  have htotal : (∑ d, W d) + ∑ d ∈ K, w d = ∑ d, w d := by
    unfold W
    rw [edge_costs,sum_sdiff (subset_univ K)]
  have hprice (x) : ∑ t, G t x = (∑ t, D t x) + Z x := by
    rw [← sum_erase_add _ _ (mem_univ v),← sum_erase_add _ (fun t => D t x) (mem_univ v)]
    have he : ∑ t ∈ univ.erase v, G t x = ∑ t ∈ univ.erase v, D t x :=
      sum_congr rfl fun t ht => by simp only [G,if_neg (mem_erase.mp ht).1]
    rw [he,hv,add_zero,show G v = Z by simp [G]]
  obtain ⟨i,x,H,hrows,hcost⟩ := test_of_reply hr hi (h W hW G hG h0) s
  choose y hy ho hd he hz using fun j => hc (x j) (hrows.2.1 j)
  choose T ht hspan hpay using fun j => repair_spans hp hq hs hp' hq' hw (y j)
  let L (j) := (H j \ K) ∪ T j
  refine ⟨i,y,L,⟨hrows.1,hy,fun j => transfer_repair hK
    (hrows.2.2.1 j) (ho j) (ht j) (hspan j),?_⟩,hd,?_⟩
  · intro j
    have hsame : y j ∘ r = x j ∘ r := funext fun k =>
      ho j _ (hout _ (hi ▸ mem_image_of_mem r (mem_univ k)))
    rw [hsame,hrows.2.2.2 j]
  have hrow (j) : rowExcess w C (y j) (L j) ≤ rowExcess W G (x j) (H j) +
      ((A + 2*b)/3 + 6 * (∑ d ∈ F, w d) - ∑ d ∈ K, w d) := by
    have hdis : Disjoint (H j \ K) (T j) :=
      disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (ht j h2)
    have hpay' := hpay j
    simp only [he j] at hpay'
    have hH : (∑ d ∈ H j, W d) = ∑ d ∈ H j \ K, w d := edge_costs _ _ _
    have hpz := hz j
    unfold rowExcess L
    rw [sum_union hdis,hH,hprice]
    unfold Z
    split_ifs at hpz hpay' ⊢ <;> unfold A <;> linarith only [htotal,hpz,hpay']
  refine (sum_le_sum fun j _ => hrow j).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  unfold A
  linarith only [hcost]

#print axioms RootedPrices.separate

/-- An even set changes f and preserves e. It changes p and q together.
Only the vertices where the change meets a star need a separate price bound. -/
theorem RootedPrices.switch_test (h : RootedPrices g u) (hg : Quartic g)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ t, StarPrice (star g t) (C t))
    (hu : C u = fun _ => 0)
    (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hp : p ∈ K) (hq : q ∈ K) (hpv : p ∈ star g v) (hqv : q ∈ star g v)
    (hne : p ≠ q) (hs : F ⊆ K)
    (hp' : Spans g (insert p F) K) (hq' : Spans g (insert q F) K)
    {Y : E → Bool} (hy : Parity g Y) (hyK : ∀ d ∉ K, Y d = false)
    (hye : Y e = false) (hyf : Y f = true) (hypq : Y p = Y q)
    {S : Finset V} (hv : v ∈ S) (hS : ∀ t ∉ S, ∀ d ∈ star g t, Y d = false)
    {a b : ℝ} (hc : ∀ y, Parity g y → y e ≠ y f →
      (∑ t ∈ S, C t y) ≤ if y p = y q then a else b)
    {r : Fin 4 → E} (hr : Function.Injective r) (hi : univ.image r = star g u) (s : Fin 4) :
    ∃ i x H, testRows g u r s i x H ∧ (∀ j, x j e ≠ x j f) ∧
      (∑ j, rowExcess w C (x j) (H j)) ≤
        a + 2*b + 18 * (∑ d ∈ F, w d) + 6 * min (w p) (w q) - 3 * ∑ d ∈ K, w d := by
  let D (t : V) := if t ∈ S then (fun _ => (0:ℝ)) else C t
  have hD (t) : StarPrice (star g t) (D t) := by
    unfold D
    split
    · exact StarPrice.zero (hg.degree t)
    exact hC t
  apply h.separate hg hw hD (by simp [D,hu]) (by simp [D,hv]) hK hp hq hpv hqv hne hs
    hp' hq' _ hr hi s
  intro x hx
  have move : ∃ y, Parity g y ∧ (∀ d, Y d = false → y d = x d) ∧
      y e ≠ y f ∧ (y p = y q ↔ x p = x q) := by
    by_cases he : x e = x f
    · refine ⟨_,hx.xor hy,fun d hd => by simp [hd],?_,?_⟩
      · simp [hye,hyf,he]
      simp [hypq]
    exact ⟨x,hx,fun _ _ => rfl,he,Iff.rfl⟩
  obtain ⟨y,hy',ho,hd,he⟩ := move
  refine ⟨y,hy',fun d h => ho d (hyK d h),hd,he,?_⟩
  have hsum : ∑ t, C t y = (∑ t, D t x) + ∑ t ∈ S, C t y := by
    conv_rhs =>
      rw [show S = univ.filter (· ∈ S) by ext; simp,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases ht : t ∈ S
    · simp [D,ht]
    simpa [D,ht] using (hC t).congr (x := y) (y := x) (fun d hm => ho d (hS t ht d hm))
  have hb := hc y hy' hd
  simp only [he] at hb
  rw [hsum]
  exact add_le_add le_rfl hb

#print axioms RootedPrices.switch_test

/-- If f has a parallel mate, changing both colors preserves parity.
The difference in the two edge prices offsets the local charge. -/
theorem RootedPrices.parallel_test (h : RootedPrices g u) (hg : Quartic g)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ t, StarPrice (star g t) (C t))
    (hu : C u = fun _ => 0) {l r : V} (hl : l ≠ u) (hr : r ≠ u) (hlr : l ≠ r)
    (hf : g f = (l,r)) (hq : g q = (l,r) ∨ g q = (r,l))
    (hne : f ≠ q) (hef : e ≠ f) (heq : e ≠ q)
    {a b : ℝ} (hc : ∀ y, Parity g y → y e ≠ y f →
      C l y + C r y ≤ if y f = y q then a else b)
    {t : Fin 4 → E} (ht : Function.Injective t) (hi : univ.image t = star g u) (s : Fin 4) :
    ∃ i x H, testRows g u t s i x H ∧ (∀ j, x j e ≠ x j f) ∧
      (∑ j, rowExcess w C (x j) (H j)) ≤ a + 2*b - 3 * |w f - w q| := by
  let K : Finset E := {f,q}
  let Y : E → Bool := fun d => if d ∈ K then true else false
  have hK (d) (hd : d ∈ K) : g d = (l,r) ∨ g d = (r,l) := by
    simp only [K,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact Or.inl hf
    exact hq
  have hs (d) (hd : d ∈ K) (v) : d ∈ star g v ↔ v = l ∨ v = r := by
    rcases hK d hd with h|h <;> by_cases h1 : l = v <;> by_cases h2 : r = v <;>
      first | exact (hlr (h1.trans h2.symm)).elim | simp [star,h,h1,h2,eq_comm (a := v)]
  have hy : Parity g Y := by
    intro v
    have ht : (∑ d ∈ star g v, (Y d).toNat) = (star g v ∩ K).card := by
      have he (d) : (Y d).toNat = if d ∈ K then 1 else 0 := by
        unfold Y
        split <;> rfl
      simp only [he,sum_boole,Nat.cast_id,filter_mem_eq_inter]
    rw [ht]
    by_cases hv : v = l ∨ v = r
    · rw [inter_eq_right.mpr (fun d hd => (hs d hd v).mpr hv),card_pair hne]
      decide
    have hh : Disjoint (star g v) K :=
      disjoint_left.mpr fun d ha hb => hv ((hs d hb v).mp ha)
    simp [disjoint_iff_inter_eq_empty.mp hh]
  have hspan (d) (hd : d ∈ K) : Spans g (insert d ∅) K := by
    intro z hz j hj
    have ha := hz d (mem_insert_self ..)
    rcases hK d hd with h1|h1 <;> rcases hK j hj with h2|h2 <;>
      rw [h1] at ha <;> rw [h2] <;> first | exact ha | exact ha.symm
  have hf' : f ∈ K := by simp [K]
  have hq' : q ∈ K := by simp [K]
  obtain ⟨i,x,H,ht',hd,hprice⟩ := h.switch_test (C := C) (e := e) (f := f)
    (a := a) (b := b) hg hw hC hu (K := K) (fun d hd => by
      rcases hK d hd with h1|h1 <;> simp [h1,hl,hr]) hf' hq'
      ((hs f hf' l).mpr (Or.inl rfl)) ((hs q hq' l).mpr (Or.inl rfl)) hne (empty_subset K)
      (hspan f hf') (hspan q hq') hy (fun d hn => by simp [Y,hn]) (by simp [Y,K,hef,heq])
      (by simp [Y,hf']) (by simp [Y,hf',hq']) (S := {l,r}) (by simp)
      (fun v hv d hd => by
        have hn : d ∉ K := fun h => hv (by simpa only [mem_insert,mem_singleton] using (hs d h v).mp hd)
        simp [Y,hn]) (fun y hy hd => by rw [sum_pair hlr]; exact hc y hy hd) ht hi s
  refine ⟨i,x,H,ht',hd,hprice.trans ?_⟩
  rw [sum_empty,show K = {f,q} by rfl,sum_pair hne]
  rcases le_total (w f) (w q) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  linarith

#print axioms RootedPrices.parallel_test
end
end RailBridge.Paired
