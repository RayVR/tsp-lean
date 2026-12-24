import ForkReduction
import CycleMidpoint.Blocks

/-!
# Two bounds on the coefficient of a failed comparison

A change on an even set preserves parity. For one bound, select the
version that separates the edges. For the other, count both versions.
They have opposite comparison bits. Only the changed row needs a new
repair inside the set.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {p q e f : E} {K F : Finset E}
    {w : E → ℝ} {C D : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {lam : ℝ}

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem even_spans (h : EvenState g K) (q : E) : Spans g (K.erase q) K := by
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

/-- For a failed test, count either one version of each row or both.
The original version keeps its repairs when both versions count. -/
private theorem comparison_change (hp : RootedPrices g u)
    (hw : ∀ d, 0 ≤ w d) (hD : ∀ t, StarPrice (star g t) (D t))
    (hu : D u = fun _ => 0)
    (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hpk : p ∈ K) (hqk : q ∈ K) (hs : F ⊆ K)
    (hp' : Spans g (insert p F) K) (hq' : Spans g (insert q F) K)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hfail : ∀ i x H, testRows g u r s i x H →
      0 < ∑ j, (rowExcess w C (x j) (H j) + lam * (2 - 3 * diff (x j e) (x j f))))
    (both : Bool) {L : ℝ}
    (hc : ∀ x, Parity g x → ∃ y, Parity g y ∧ (∀ d ∉ K, y d = x d) ∧
      (2 - 3 * diff (y e) (y f)) + (if both then 2 - 3 * diff (x e) (x f) else 0) =
        (if both then 1 else -1) ∧
      (∑ t, C t y) + (if both then ∑ t, C t x else 0) +
        (if y p = y q then 6 * min (w p) (w q) else 0) ≤
        (∑ t, D t x) + L + 2 * min (w p) (w q)) :
    0 < L + 6 * (∑ d ∈ F, w d) + 2 * min (w p) (w q) - (∑ d ∈ K, w d) +
      lam * (if both then 1 else -1) := by
  let W d := (if d ∈ K then 0 else w d) + (if both then w d else 0)
  have hW (d) : 0 ≤ W d := by
    unfold W
    split_ifs <;> linarith only [hw d]
  have hsum (H : Finset E) :
      (∑ d ∈ H, W d) = (∑ d ∈ H \ K, w d) + if both then ∑ d ∈ H, w d else 0 := by
    unfold W
    rw [sum_add_distrib,edge_costs]
    cases both <;> simp
  have htotal : (∑ d, W d) + (∑ d ∈ K, w d) = (∑ d, w d) + if both then ∑ d, w d else 0 := by
    rw [hsum,add_right_comm,sum_sdiff (subset_univ K)]
  obtain ⟨i,x,H,hrows,hcost⟩ := test_of_reply hr hi (hp W hW D hD hu) s
  choose y hy ho hd hz using fun j => hc (x j) (hrows.2.1 j)
  choose T ht hspan hpay using fun j => repair_spans hpk hqk hs hp' hq' hw (y j)
  let J (j) := (H j \ K) ∪ T j
  have hrows' : testRows g u r s i y J := by
    refine ⟨hrows.1,hy,fun j => transfer_repair hK (hrows.2.2.1 j) (ho j) (ht j) (hspan j),?_⟩
    intro j
    have heq : y j ∘ r = x j ∘ r := by
      funext k
      apply ho j
      intro hk
      have hh : r k ∈ star g u := hi ▸ mem_image_of_mem r (mem_univ k)
      simp [star,(hK _ hk).1,(hK _ hk).2] at hh
    rw [heq,hrows.2.2.2 j]
  let A (x : E → Bool) (H : Finset E) := rowExcess w C x H + lam * (2 - 3 * diff (x e) (x f))
  let M := L + 6 * (∑ d ∈ F, w d) + 2 * min (w p) (w q) - (∑ d ∈ K, w d) +
    lam * (if both then 1 else -1)
  have hrow (j) : A (y j) (J j) + (if both then A (x j) (H j) else 0) ≤
      rowExcess W D (x j) (H j) + M := by
    have hdis : Disjoint (H j \ K) (T j) :=
      disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (ht j h2)
    have hac := congrArg (lam * ·) (hd j)
    simp only [mul_add] at hac
    have hz' := hz j
    have ht' := hpay j
    unfold A J rowExcess M
    rw [sum_union hdis,hsum]
    split_ifs at ht' hz' hac htotal ⊢ <;> linarith only [ht',hz',hac,htotal]
  have hpos : 0 < ∑ j, (A (y j) (J j) + (if both then A (x j) (H j) else 0)) := by
    rw [sum_add_distrib]
    split_ifs
    · exact add_pos (hfail i _ _ hrows') (hfail i _ _ hrows)
    simpa only [sum_const_zero,add_zero] using hfail i _ _ hrows'
  have hh := hpos.trans_le (sum_le_sum fun j _ => hrow j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  change 0 < M
  linarith only [hh,hcost]

/-- A change on arms zero and one exchanges states zero and one.
It also exchanges the other two states. -/
private theorem changed_states (z : Fin 4 → ℝ) (x y : Fin 4 → Bool) (both b : Bool)
    (hb : both = true → b = true) (h0 : y 0 = (x 0 ^^ b)) (h1 : y 1 = (x 1 ^^ b))
    (h2 : y 2 = x 2) :
    let cost := fun a c : ℝ => if both then a + c else max a c
    z (cutState y) + (if both then z (cutState x) else 0) ≤
      if x 0 = x 1 then cost (z 0) (z 1) else cost (z 2) (z 3) := by
  intro cost
  have heq : y 0 = y 1 ↔ x 0 = x 1 := by simp [h0,h1]
  have hne : y 0 = y 2 ↔ ((x 0 = x 2) ↔ b = false) := by
    rw [h0,h2]
    exact (show ∀ a c d : Bool, (a ^^ d) = c ↔ ((a = c) ↔ d = false) by decide) _ _ _
  unfold cutState cost
  cases both <;> cases b <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
    simp [heq,hne,h₀,h₁,h₂,add_comm] at hb ⊢

/-- The active vertices have two incident edges of the change.
Number those edges first. Other stars keep their state. -/
private theorem two_charges (hp : RootedPrices g u) (hg : Quartic g)
    (hw : ∀ d, 0 ≤ w d) (hu : C u = fun _ => 0)
    (hK : ∀ d ∈ K, (g d).1 ≠ u ∧ (g d).2 ≠ u)
    (hs : F ⊆ K) (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hfail : ∀ i x H, testRows g u r s i x H →
      0 < ∑ j, (rowExcess w C (x j) (H j) + lam * (2 - 3 * diff (x j e) (x j f))))
    {Y : E → Bool} (hy : Parity g Y) (hyK : ∀ d ∉ K, Y d = false)
    (hye : Y e = false) (hyf : Y f = true)
    {S : Finset V} (hv : v ∈ S) (hS : ∀ t ∉ S, ∀ d ∈ star g t, Y d = false)
    (hC : ∀ t ∉ S, StarPrice (star g t) (C t))
    {a : V → Fin 4 → E} (hin : ∀ t ∈ S, Function.Injective (a t))
    (him : ∀ t ∈ S, univ.image (a t) = star g t)
    (ha : ∀ t ∈ S, ∀ i, Y (a t i) = decide (i = 0 ∨ i = 1))
    (hp' : Spans g (insert (a v 0) F) K) (hq' : Spans g (insert (a v 1) F) K)
    {z : V → Fin 4 → ℝ} (hz : ∀ t ∈ S, ∀ x, Parity g x → C t x = z t (cutState (x ∘ a t)))
    (both : Bool) :
    let cost := fun b c : ℝ => if both then b + c else max b c
    0 < (∑ t ∈ S, (cost (z t 0) (z t 1) + 2 * cost (z t 2) (z t 3))/3) +
      6 * (∑ d ∈ F, w d) + 2 * min (w (a v 0)) (w (a v 1)) - (∑ d ∈ K, w d) +
      lam * (if both then 1 else -1) := by
  intro cost
  let m := min (w (a v 0)) (w (a v 1))
  let A (t) := cost (z t 0) (z t 1)
  let B (t) := cost (z t 2) (z t 3)
  let L (t) := (A t + 2 * B t)/3
  let A' (t) := A t + if t = v then 6 * m else 0
  let D (t) (x : E → Bool) := if t ∈ S then
      (if x (a t 0) = x (a t 1) then A' t else B t) - (A' t + 2 * B t)/3
    else (if both then 2 else 1 : ℝ) * C t x
  have hstar (t) (ht : t ∈ S) (i) : a t i ∈ star g t :=
    (him t ht) ▸ mem_image_of_mem (a t) (mem_univ i)
  have hmem (t) (ht : t ∈ S) (i : Fin 4) (h : i = 0 ∨ i = 1) : a t i ∈ K := by
    by_contra hn
    have hh := hyK _ hn
    simp [ha t ht,h] at hh
  have hout : u ∉ S := by
    intro hu
    obtain ⟨h1,h2⟩ := hK _ (hmem u hu 0 (.inl rfl))
    have hh := hstar u hu 0
    simp [star,h1,h2] at hh
  have hD (t) : StarPrice (star g t) (D t) := by
    by_cases ht : t ∈ S
    · simpa only [D,if_pos ht] using StarPrice.two_values hg
        (hstar t ht 0) (hstar t ht 1) ((hin t ht).ne (by decide)) (A' t) (B t)
    simpa only [D,if_neg ht] using (hC t ht).scale
      (show (0:ℝ) ≤ if both then 2 else 1 by split <;> norm_num)
  apply comparison_change (L := ∑ t ∈ S, L t) hp hw hD (by funext x; simp [D,hout,hu])
    hK (hmem v hv 0 (.inl rfl)) (hmem v hv 1 (.inr rfl)) hs hp' hq' hr hi hfail both
  intro x hx
  let b := both || decide (x e = x f)
  let y d := x d ^^ (Y d && b)
  have hboth : both = true → b = true := by intro hb; simp [b,hb]
  have hyp : Parity g y := by
    unfold y
    cases b
    · simpa using hx
    simpa using hx.xor hy
  have ho (d) (hd : Y d = false) : y d = x d := by simp [y,hd]
  have heq (t) (ht : t ∈ S) : y (a t 0) = y (a t 1) ↔ x (a t 0) = x (a t 1) := by
    simp [y,ha t ht]
  refine ⟨y,hyp,fun d hd => ho d (hyK _ hd),?_,?_⟩
  · simp only [y,hye,hyf,Bool.false_and,Bool.true_and,Bool.xor_false]
    unfold b diff
    cases both <;> cases x e <;> cases x f <;> norm_num
  let R := if x (a v 0) = x (a v 1) then 6 * m else 0
  have hrow (t) : C t y + (if both then C t x else 0) + (if t = v then R else 0) ≤
      D t x + (if t ∈ S then L t else 0) + if t = v then 2 * m else 0 := by
    by_cases ht : t ∈ S
    · have hpair : z t (cutState (y ∘ a t)) + (if both then z t (cutState (x ∘ a t)) else 0) ≤
          if x (a t 0) = x (a t 1) then A t else B t := by
        apply changed_states _ _ _ _ b hboth <;> simp [y,ha t ht]
      rw [hz t ht y hyp,hz t ht x hx]
      unfold D A' L
      simp only [if_pos ht]
      by_cases he : t = v
      · subst t
        unfold R
        split_ifs at hpair ⊢ <;> linarith only [hpair]
      simp only [if_neg he,add_zero]
      linarith only [hpair]
    have he : t ≠ v := by rintro rfl; contradiction
    have hc : C t y = C t x := (hC t ht).congr (fun d hd => ho d (hS t ht d hd))
    cases both <;> simp [D,ht,he,hc,two_mul]
  have hh := sum_le_sum (s := univ) fun t _ => hrow t
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,← sum_filter,filter_mem_eq_inter,
    univ_inter] at hh
  simp only [heq v hv]
  cases both <;> simpa [R,m] using hh

/-- In any failed comparison, each circuit through f that avoids the root
restricts the coefficient from both sides. At each vertex the first two
positions are the edges of that circuit. The vertex v is arbitrary. -/
theorem RootedPrices.circuit_window (hp : RootedPrices g u) (hg : Quartic g)
    (hw : ∀ d, 0 ≤ w d) (hu : C u = fun _ => 0)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hfail : ∀ i x H, testRows g u r s i x H →
      0 < ∑ j, (rowExcess w C (x j) (H j) + lam * (2 - 3 * diff (x j e) (x j f))))
    (hK : Circuit g K) (ho : u ∉ vertices g K) (he : e ∉ K) (hf : f ∈ K)
    (hC : ∀ t ∉ vertices g K, StarPrice (star g t) (C t))
    {a : V → Fin 4 → E} (hin : ∀ t ∈ vertices g K, Function.Injective (a t))
    (him : ∀ t ∈ vertices g K, univ.image (a t) = star g t)
    (ha : ∀ t ∈ vertices g K, K ∩ star g t = {a t 0,a t 1})
    {z : V → Fin 4 → ℝ} (hz : ∀ t ∈ vertices g K, ∀ x, Parity g x →
      C t x = z t (cutState (x ∘ a t))) (hv : v ∈ vertices g K) :
    let T := 5 * (∑ d ∈ K \ {a v 0,a v 1}, w d) - |w (a v 0) - w (a v 1)|
    (-(∑ t ∈ vertices g K, (z t 0 + z t 1 + 2 * (z t 2 + z t 3))/3) - T < lam) ∧
      lam < (∑ t ∈ vertices g K, (max (z t 0) (z t 1) + 2 * max (z t 2) (z t 3))/3) + T := by
  intro T
  let Y (d) := decide (d ∈ K)
  have hy : Parity g Y := by
    intro t
    have hcard : (∑ d ∈ star g t, (Y d).toNat) = (K ∩ star g t).card := by
      rw [inter_comm,← filter_mem_eq_inter,card_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases hh : d ∈ K <;> simp [Y,hh]
    rw [hcard]
    exact degree_even hK.even t
  have hout (d) (hd : d ∈ K) : (g d).1 ≠ u ∧ (g d).2 ≠ u :=
    ⟨fun h => ho (h ▸ (ends_mem hd).1), fun h => ho (h ▸ (ends_mem hd).2)⟩
  have hS (t) (ht : t ∉ vertices g K) (d) (hd : d ∈ star g t) : Y d = false := by
    suffices d ∉ K by simp [Y,this]
    intro h
    obtain ⟨h1,h2⟩ := ends_mem (g := g) h
    by_cases he : (g d).1 = t
    · exact ht (he ▸ h1)
    have he' : (g d).2 = t := by simpa [star,he] using hd
    exact ht (he' ▸ h2)
  have hY (t) (ht : t ∈ vertices g K) (i) : Y (a t i) = decide (i = 0 ∨ i = 1) := by
    have hst : a t i ∈ star g t := (him t ht) ▸ mem_image_of_mem _ (mem_univ i)
    have hiff : a t i ∈ K ↔ a t i ∈ K ∩ star g t := by simp [hst]
    simp only [Y,hiff,ha t ht,mem_insert,mem_singleton,(hin t ht).eq_iff]
  let F := K \ {a v 0,a v 1}
  have hpq : a v 0 ≠ a v 1 := (hin v hv).ne (by decide)
  have hsub : ({a v 0,a v 1} : Finset E) ⊆ K := by
    rw [← ha v hv]
    exact inter_subset_left
  have hfirst : Spans g (insert (a v 0) F) K := by
    intro z h
    refine even_spans hK.even (a v 1) z (fun d hd => h d ?_)
    simp [F] at hd ⊢
    tauto
  have hsecond : Spans g (insert (a v 1) F) K := by
    intro z h
    refine even_spans hK.even (a v 0) z (fun d hd => h d ?_)
    simp [F] at hd ⊢
    tauto
  have hbound := two_charges hp hg hw hu hout (show F ⊆ K from sdiff_subset) hr hi hfail hy
    (fun d hd => by simp [Y,hd]) (by simp [Y,he]) (by simp [Y,hf]) hv hS hC hin him hY
    hfirst hsecond hz
  have htotal : (∑ d ∈ F, w d) + (w (a v 0) + w (a v 1)) = ∑ d ∈ K, w d := by
    rw [← sum_pair hpq,sum_sdiff hsub]
  have ht : T = 6 * (∑ d ∈ F, w d) + 2 * min (w (a v 0)) (w (a v 1)) - ∑ d ∈ K, w d := by
    change 5 * (∑ d ∈ F, w d) - _ = _
    rcases le_total (w (a v 0)) (w (a v 1)) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [htotal]
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [htotal]
  rw [ht]
  have hlo := hbound true
  have hhi := hbound false
  simp only [if_true,Bool.false_eq_true,if_false] at hlo hhi
  constructor <;> linarith only [hlo,hhi]

#print axioms RootedPrices.circuit_window
end
end RailBridge.Paired
