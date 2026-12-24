import RemovalFloor
import SwitchBarrier

/-!
# An even change through a vertex before removal

Use the original edge and state prices for all choices of the vertex.
Pair the two changed arms. In the smaller graph the change reverses
the comparison. The other changed edges can replace the new edge.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {Z : Fin 4 → ℝ} {δ : ℝ} {u : Rest v} {Y : E → Bool}

omit [Fintype V] in
/-- The remaining stars keep their coefficients and port orders. -/
def Arms.carry_pairs (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (P : PairCharges g u.val C) : PairCharges (smooth g a) u (carry g v p C) where
  d t := collapse g v p ∘ P.d t.val
  a t := P.a t.val
  inj t := by
    have hm (i) : P.d t.val i ∈ star g t.val :=
      (P.star_eq t.val) ▸ mem_image_of_mem _ (mem_univ i)
    exact fun i j he => P.inj _ (h.local_inj hl t (hm i) (hm j) he)
  star_eq t := by rw [← image_image,P.star_eq,h.local_image hl]
  root := P.root
  read t _ hy := P.read _ _ (h.parity hl hy)

omit [Fintype V] in
private theorem Arms.turn_parity (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hy : Parity g Y) (ht : ∀ i, Y (p i) = decide (i = 2 ∨ i = 3)) :
    ∃ y : Smaller g v → Bool, Parity (smooth g a) y ∧
      y (.inl false) = false ∧ y (.inl true) = true ∧
      ∀ d, y (collapse g v p d) = Y d := by
  let y : Smaller g v → Bool := Sum.elim id fun d => Y d.val
  have he (d) : y (collapse g v p d) = Y d := by
    rcases h.cases hl d with ⟨d,rfl⟩|⟨i,rfl⟩
    · rw [collapse_keep]; rfl
    rw [h.at_arm,ht]; rfl
  refine ⟨y,fun t => ?_,rfl,rfl,he⟩
  rw [h.local_count hl]
  simpa only [he] using hy t.val

/-- Pair arms two and three along the change. The other pair can meet
the root. The price of the larger changed arm stays on the left. -/
theorem Arms.turn_bound (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hu : ∀ i, a i = u → i = 0)
    (hb : TestFloor g u.val r s w (fun y => ∑ t, C t y) δ)
    (hz : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = Z (cutState (y ∘ p)))
    (P : PairCharges g u.val C) (hm : ∀ t, ∃ m : Fin 3, ∀ j, j ≠ m → P.a t j ≤ 0)
    (hp : RootedPrices (smooth g a) u) (hg : Quartic (smooth g a))
    (hr : Function.Injective r) (hi : univ.image r = star g u.val)
    (hC : ∀ t, StarPrice (star g t) (C t)) (h0 : C u.val = fun _ => 0)
    (hy : Parity g Y) (ht : ∀ i, Y (p i) = decide (i = 2 ∨ i = 3))
    (ho : ∀ d ∈ star g u.val, Y d = false) {L : ℝ}
    (hL : L = 0 ∨ ∃ t, t ≠ v ∧ ∃ d q b, d ∈ star g t ∧ q ∈ star g t ∧ b ∈ star g t ∧
      d ≠ q ∧ Y d = true ∧ Y q = true ∧ Y b = false ∧
      (d ∉ star g v → L ≤ w d) ∧ (q ∉ star g v → L ≤ w q)) :
    (δ + spare a u (w ∘ p) - (Z 0 + 6 * leastArm a u (w ∘ p) + 2 * Z 1) / 3 +
        2/3 * |max (w (p 2)) (w (p 3)) - L| ≤
      10/3 * ((∑ d : Keep g v, if Y d.val then w d.val else 0) - L) +
        ∑ t : Rest v, ∑ j : Fin 3, if Y (P.d t.val 0) = Y (P.d t.val j.succ)
          then 0 else max 0 (P.a t.val j)) ∧
    6 * δ + 6 * spare a u (w ∘ p) - 18 * leastArm a u (w ∘ p) +
        3 * |max (w (p 2)) (w (p 3)) - L| ≤
      15 * ((∑ d : Keep g v, if Y d.val then w d.val else 0) - L) +
        2 * (Z 0 + 2 * Z 1) + ∑ t, (C t (fun _ => false) - C t Y) := by
  obtain ⟨y,hey,he,hf,hread⟩ := h.turn_parity hl hy ht
  obtain ⟨hr',hi',_⟩ := h.test_data hl u hr hi hC h0
  let Q := h.carry_pairs hl (u := u) P
  let e : Smaller g v := .inl false
  let f : Smaller g v := .inl true
  let K := color y true
  let W := jointCost g a u w p
  have hout (d) (hd : d ∈ K) : (smooth g a d).1 ≠ u ∧ (smooth g a d).2 ≠ u := by
    have htrue := (mem_filter.mp hd).2
    rcases d with b|d
    · cases b
      · simp [he] at htrue
      exact ⟨fun hh => (by decide : (2:Fin 4) ≠ 0) (hu _ hh),
        fun hh => (by decide : (3:Fin 4) ≠ 0) (hu _ hh)⟩
    have hne : d.val ∉ star g u.val := by
      intro hh
      have h' := hread d.val
      rw [collapse_keep,htrue,ho _ hh] at h'
      contradiction
    have hng : (g d.val).1 ≠ u.val ∧ (g d.val).2 ≠ u.val := by
      by_cases h1 : (g d.val).1 = u.val
      · exact (hne (by simp [star,h1,Ne.symm (h1 ▸ hl d.val)])).elim
      refine ⟨h1,fun h2 => hne (by simp [star,h1,h2])⟩
    exact ⟨fun h => hng.1 (congrArg Subtype.val h),fun h => hng.2 (congrArg Subtype.val h)⟩
  have hfK : f ∈ K := mem_filter.mpr ⟨mem_univ _,hf⟩
  have hs := h.removal_floor hl hu hb hz (fun _ => 0) (by simp)
  simp only [mul_zero,sub_zero] at hs
  have hmark (t) : ∃ m : Fin 3, ∀ j, j ≠ m →
      y (Q.d t 0) = y (Q.d t j.succ) → Q.a t j ≤ 0 := by
    obtain ⟨m,hm⟩ := hm t.val
    exact ⟨m,fun j hj _ => hm _ hj⟩
  obtain ⟨hc,hc'⟩ := hs.switch_prices Q hp hg hr' hi' hout hey (rfl : color y true = K)
    hmark (show y e ≠ y f by simp [e,f,he,hf]) hfK (L := L) (by
      rcases hL with rfl|⟨t,htv,d,q,b,hd,hq,hb,hn,hdY,hqY,hbY,hdw,hqw⟩
      · exact .inl rfl
      let t' : Rest v := ⟨t,htv⟩
      have hm' {x} (hx : x ∈ star g t) :
          collapse g v p x ∈ star (smooth g a) t' :=
        h.local_image hl t' ▸ mem_image_of_mem _ hx
      have hw {x} (hx : Y x = true) (hx' : x ∉ star g v → L ≤ w x)
          (hn : collapse g v p x ≠ f) : L ≤ W (collapse g v p x) := by
        rcases h.cases hl x with ⟨z,rfl⟩|⟨j,rfl⟩
        · rw [collapse_keep]
          exact hx' (by simp [star,z.property])
        rw [h.at_arm,← ht j,hx] at hn
        exact (hn rfl).elim
      exact .inr ⟨t',_,_,_,hm' hd,hm' hq,hm' hb,fun he => hn (h.local_inj hl t' hd hq he),
        by simp [K,color,hread,hdY],by simp [K,color,hread,hqY],by simp [K,color,hread,hbY],
        hw hdY hdw,hw hqY hqw⟩)
  have hprice : ∑ d ∈ K.erase f, W d = ∑ d : Keep g v, if Y d.val then w d.val else 0 := by
    have hi (d : Keep g v) : y (.inr d) = Y d.val := by rw [← collapse_keep p d,hread]
    rw [show K.erase f = univ.filter (fun d => d ≠ f ∧ y d = true) by ext; simp [K,color],
      sum_filter,Fintype.sum_sum_type,Fintype.sum_bool]
    simp [he,hf,f,hi,W,jointCost,jointPrice]
  unfold W at hprice
  simp only [Q,carry_pairs,Function.comp_apply,hread] at hc
  rw [hprice] at hc hc'
  constructor
  · change _ + 2/3 * |jointCost g a u w p f - L| ≤ _
    linarith only [hc]
  have hcomp : y ∘ collapse g v p = Y := funext hread
  have hid : (fun _ : Smaller g v => false) ∘ collapse g v p = fun _ => false := rfl
  simp only [carry,hcomp,hid] at hc'
  have hv := hz Y (hy v)
  rw [show cutState (Y ∘ p) = 1 by simp [cutState,ht]] at hv
  have hv' : C v (fun _ => false) = Z 0 := hz (fun _ => false) (by simp)
  rw [RailBridge.Paired.rest_sum v (fun t => C t (fun _ => false) - C t Y)]
  change _ + 3 * |jointCost g a u w p f - L| ≤ _
  linarith only [hc',hv,hv']

#print axioms Arms.turn_bound

end
end RailBridge.Paired
