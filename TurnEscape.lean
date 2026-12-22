import EulerReach
import TurnAlternative
import MarkedIsolation

/-!
# Obstruction support away from two vertices

Let two adjacent vertices have one common edge.
A binary flow that is constant on each other star is constant everywhere.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}

variable {s t : V}

omit [Fintype V] in
private theorem rest_constant (hg : Quartic g) (hst : s ≠ t)
    (he : (star g s ∩ star g t).card = 1) (f : V → ZMod 2)
    (hf : ∀ e, (g e).1 ≠ s → (g e).1 ≠ t → (g e).2 ≠ s → (g e).2 ≠ t →
      f (g e).1 = f (g e).2) :
    ∃ c, ∀ v, v ≠ s → v ≠ t → f v = c := by
  let b (v : V) := decide (v = s ∨ v = t)
  let l (a : ZMod 2) (v : V) := !b v && decide (f v = a)
  have hb : boundary g (l 0) + boundary g (l 1) = boundary g b := by
    unfold boundary
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have hk : b (g e).1 = false → b (g e).2 = false → f (g e).1 = f (g e).2 := by
      simp [b]
      exact hf e
    exact (show ∀ u v : Bool, ∀ a c : ZMod 2, (u = false → v = false → a = c) →
      jump (!u && decide (a = 0)) (!v && decide (c = 0)) +
      jump (!u && decide (a = 1)) (!v && decide (c = 1)) = jump u v by decide)
      _ _ _ _ hk
  by_contra! hn
  have h4 (a : ZMod 2) : 4 ≤ boundary g (l a) := by
    obtain ⟨v,hv,hv',ha⟩ := hn (1 + a)
    have h : f v = a := (show ∀ x y : ZMod 2, x ≠ 1+y → x = y by decide) _ _ ha
    exact hg.cuts _ ⟨v,s,by simp [l,b,h,hv,hv']⟩
  have ha := h4 0
  have hc := h4 1
  have hd : boundary g b + 2 * (star g s ∩ star g t).card = 8 := pair_boundary hg hst
  omega

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem turn_of_const (p : V → Fin 4 → E) (d : V → ZMod 2)
    (hx : ∀ e f, x e = x f) (v : V) : turn p d v x = 0 := by
  simp only [turn,marks,hx (p v 1) (p v 0),hx (p v 2) (p v 0),
    CharTwo.add_self_eq_zero,mul_zero,add_zero]

/-- A flow that varies only at two adjacent vertices needs a parallel edge. -/
theorem flat_away (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hst : s ≠ t)
    (he : (star g s ∩ star g t).card = 1) (hx : Flow g x)
    (hv : ∀ v, v ≠ s → v ≠ t → ∀ a ∈ star g v, ∀ b ∈ star g v, x a = x b) :
    ∀ a b, x a = x b := by
  classical
  choose e hmem using fun v => card_pos.mp (show 0 < (star g v).card by rw [hg.degree];decide)
  have hf (i) (ha : (g i).1 ≠ s) (hb : (g i).1 ≠ t)
      (hc : (g i).2 ≠ s) (hd : (g i).2 ≠ t) : x (e (g i).1) = x (e (g i).2) :=
    (hv _ ha hb _ (hmem _) i (end_stars hl i).1).trans
      (hv _ hc hd i (end_stars hl i).2 _ (hmem _))
  obtain ⟨c,hc⟩ := rest_constant hg hst he (fun v => x (e v)) hf
  obtain ⟨a,ha⟩ := card_eq_one.mp he
  have hs : a ∈ star g s := (mem_inter.mp (ha.symm ▸ mem_singleton_self a :
    a ∈ star g s ∩ star g t)).1
  have hother (i : E) (hi : i ≠ a) : x i = c := by
    have h (v : V) (hvs : v ≠ s) (hvt : v ≠ t) (hiv : i ∈ star g v) : x i = c :=
      (hv _ hvs hvt _ hiv _ (hmem v)).trans (hc v hvs hvt)
    by_cases h₁ : (g i).1 = s ∨ (g i).1 = t
    · by_cases h₂ : (g i).2 = s ∨ (g i).2 = t
      · exfalso
        apply hi
        rw [← mem_singleton,← ha]
        rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
        · exact (hl i (h₁.trans h₂.symm)).elim
        · simp [Paired.star,h₁,h₂,hst,hst.symm]
        · simp [Paired.star,h₁,h₂,hst,hst.symm]
        · exact (hl i (h₁.trans h₂.symm)).elim
      exact h _ (not_or.mp h₂).1 (not_or.mp h₂).2 (end_stars hl i).2
    exact h _ (not_or.mp h₁).1 (not_or.mp h₁).2 (end_stars hl i).1
  have hh : x a = c := by
    have hz := flow_stars.mp hx s
    have hc' : ∑ _ ∈ star g s, c = 0 := by
      rw [sum_const,hg.degree,nsmul_eq_mul]
      have : ((4 : ℕ) : ZMod 2) = 0 := by decide
      rw [this,zero_mul]
    have h0 : ∑ i ∈ star g s, (x i - c) = 0 := by rw [sum_sub_distrib,hz,hc',sub_zero]
    rw [sum_eq_single_of_mem a hs (fun i _ hi => sub_eq_zero.mpr (hother i hi))] at h0
    exact sub_eq_zero.mp h0
  have hc' (i : E) : x i = c := by
    by_cases hi : i = a
    · rwa [hi]
    exact hother i hi
  exact fun i j => (hc' i).trans (hc' j).symm

theorem TurnObstruction.active (h : TurnObstruction g p d U s t x)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hst : s ≠ t)
    (he : (star g s ∩ star g t).card = 1) :
    ∃ v, v ≠ s ∧ v ≠ t ∧ ∃ a ∈ star g v, ∃ b ∈ star g v, x a ≠ x b := by
  by_contra! hn
  have hc := flat_away hg hl hst he h.1 hn
  have h1 := h.2.1
  simp [turn_of_const p d hc] at h1

theorem TurnObstruction.flat (h : TurnObstruction g p d U s t x)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (v : V) (hv : v ≠ t) (hc : contact p d U s v) :
    ∀ a ∈ star g v, ∀ b ∈ star g v, x a = x b := by
  have hf := star_flat hp h.1 v (h.2.2 v hc).1 ((h.2.2 v hc).2 hv)
  exact fun a ha b hb => (hf _ ha).trans (hf _ hb).symm

#print axioms TurnObstruction.active
#print axioms TurnObstruction.flat
end
end RailBridge.Turns

/-!
# Escape from a specified space of obstruction flows

Select two edge labels. One basis has no obstruction in their span modulo constants.
The graph and all marks stay fixed.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}

variable {s t : V}

omit [Fintype V] [DecidableEq E] in
private theorem select_star_test (g : E → V × V) (hst : s ≠ t) (x : E → ZMod 2) :
    ∃ r, r ≠ s ∧ ∀ v, v ≠ s → v ≠ t → ∀ a ∈ star g v, ∀ b ∈ star g v, x a ≠ x b →
      r ≠ t ∧ ∃ i ∈ star g r, ∃ j ∈ star g r, x i ≠ x j := by
  by_cases he : ∃ v, v ≠ s ∧ v ≠ t ∧ ∃ i ∈ star g v, ∃ j ∈ star g v, x i ≠ x j
  · obtain ⟨v,hvs,hvt,hx⟩ := he
    exact ⟨v,hvs,fun _ _ _ _ _ _ _ _ => ⟨hvt,hx⟩⟩
  exact ⟨t,hst.symm,fun v hv hv' a ha b hb h => (he ⟨v,hv,hv',a,ha,b,hb,h⟩).elim⟩

/-- A suitable basis has no obstruction in the specified plane modulo constants. -/
theorem escape_plane (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (hst : s ≠ t) (he : (star g s ∩ star g t).card = 1) (x y : E → ZMod 2) :
    ∃ d U, TurnBasis g p d U ∧ ∀ a b c : ZMod 2,
      ¬ TurnObstruction g p d U s t (fun i => a * x i + b * y i + c) := by
  obtain ⟨r,hrs,hr⟩ := select_star_test g hst x
  have reduce : ∃ k : ZMod 2, ∀ d U, contact p d U s r → ∀ a b c : ZMod 2,
      TurnObstruction g p d U s t (fun i => a * x i + b * y i + c) →
      ∀ v, v ≠ s → v ≠ t → ∀ i ∈ star g v, ∀ j ∈ star g v,
        a * (x i - x j) = b * (k * (x i - x j)) := by
    by_cases h : r ≠ t ∧ ∃ i ∈ star g r, ∃ j ∈ star g r, x i ≠ x j
    · obtain ⟨hrt,i,hi,j,hj,hij⟩ := h
      refine ⟨y i - y j,fun d U hc a b c ho v _ _ e _ f _ => ?_⟩
      have hh := ho.flat hp r hrt hc i hi j hj
      have ha : a = b * (y i - y j) :=
        (show ∀ a b c u v f h : ZMod 2, u ≠ v → a*u + b*f + c = a*v + b*h + c →
          a = b * (f-h) by decide) _ _ _ _ _ _ _ hij hh
      rw [ha,mul_assoc]
    refine ⟨0,fun _ _ _ _ _ _ _ v hv hv' i hi j hj => ?_⟩
    have hij : x i = x j := by_contra (fun h' => h (hr v hv hv' i hi j hj h'))
    rw [hij,sub_self,mul_zero,mul_zero,mul_zero]
  obtain ⟨k,hk⟩ := reduce
  let z (e : E) := k * x e + y e
  obtain ⟨w,hws,hw⟩ := select_star_test g hst z
  obtain ⟨d,U,h,hr',hw'⟩ := two_contacts hg hl hp hrs hws
  refine ⟨d,U,h,fun a b c ho => ?_⟩
  have hd (v) (hv : v ≠ s) (hv' : v ≠ t) (i : E) (hi : i ∈ star g v)
      (j : E) (hj : j ∈ star g v) :
      a*x i + b*y i + c - (a*x j + b*y j + c) = b * (z i - z j) := by
    have hh := hk d U hr' a b c ho v hv hv' i hi j hj
    unfold z
    linear_combination hh
  obtain ⟨v,hv,hv',i,hi,j,hj,hij⟩ := ho.active hg hl hst he
  have hn := sub_ne_zero.mpr hij
  rw [hd v hv hv' i hi j hj] at hn
  have hb : b ≠ 0 := left_ne_zero_of_mul hn
  obtain ⟨hwt,u,hu,l,hl',hul⟩ := hw v hv hv' i hi j hj
    (sub_ne_zero.mp (right_ne_zero_of_mul hn))
  have hh := hd w hws hwt u hu l hl'
  rw [ho.flat hp w hwt hw' u hu l hl',sub_self] at hh
  exact mul_ne_zero hb (sub_ne_zero.mpr hul) hh.symm

/-- If independent rows do not exist, no such space contains all obstruction flows. -/
theorem obstruction_outside (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (hst : s ≠ t) (he : (star g s ∩ star g t).card = 1)
    (hn : ¬ ∃ X, IndependentTriple g s t (fun v => p v 0) (fun v => p v 1) X)
    (x y : E → ZMod 2) :
    ∃ d U F, TurnBasis g p d U ∧ TurnObstruction g p d U s t F ∧
      ∀ a b c : ZMod 2, F ≠ (fun i => a * x i + b * y i + c) := by
  obtain ⟨d,U,h,ha⟩ := escape_plane hg hl hp hst he x y
  have hz : ¬ ∃ z, SwitchSolution g p d U s t z := by
    rintro ⟨z,hz⟩
    exact hn ⟨_,hz.independent h hg hl hp hst⟩
  rw [h.switch_iff hp,not_not] at hz
  obtain ⟨F,hF⟩ := hz
  exact ⟨d,U,F,h,hF,fun a b c heq => ha a b c (heq ▸ hF)⟩

#print axioms escape_plane
#print axioms obstruction_outside
end
end RailBridge.Turns

/-!
# Two connected colors with three specified common vertices

Each mixed nonroot vertex separates its two specified edges.
The two colors occur at each of the three vertices.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem same_bit (a b : ZMod 2) (h : decide (a = 1) = decide (b = 1)) : a = b := by
  exact (show ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b by decide) a b h

/-- This construction gives one sample and makes no assertion about its probability. -/
theorem three_live (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {s a b : V} (ha : a ≠ s) (hb : b ≠ s)
    (A B : V → E) (hm : ∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) :
    ∃ y, Parity g y ∧
      (∀ c (z : V → Bool), PairRank.Flat g (color y c) z → ∀ u v,
        (∃ e ∈ star g u, y e = c) → (∃ e ∈ star g v, y e = c) → z u = z v) ∧
      (∀ c, ∃ e ∈ star g s, y e = c) ∧ y (A a) ≠ y (B a) ∧ y (A b) ≠ y (B b) ∧
      ∀ v, v ≠ s → y (A v) = y (B v) → ∀ e ∈ star g v, y e = y (A v) := by
  choose p hp using fun v => order_marks _ (hg.degree v) (hm v).1 (hm v).2.1 (hm v).2.2
  have hh (v) := And.intro (hp v).1 (hp v).2.1
  obtain ⟨d,U,h,h₁,h₂⟩ := two_contacts hg hl hh ha hb
  let y := paintBit (U s)
  have he (v) (hv : y (A v) = y (B v)) : marks p v (U s) = 0 := by
    rw [marks,(hp v).2.2.1,(hp v).2.2.2,same_bit _ _ hv,CharTwo.add_self_eq_zero]
  have hd (v) (hv : contact p d U s v) : y (A v) ≠ y (B v) := by
    intro hy
    exact zero_ne_one ((he v hy).symm.trans (h.at_contact hh hv))
  refine ⟨y,flow_parity (h s).1,?_,?_,hd a h₁,hd b h₂,?_⟩
  · intro c z hz
    let f (v : V) : ZMod 2 := if z v then 1 else 0
    let w : ZMod 2 := if c then 1 else 0
    have hk (e : E) (hew : U s e = w) : Binary.diff g f e = 0 := by
      have hec : y e = c := by simp [y,paintBit,hew,w]
      simp only [Binary.diff,f,hz e (mem_filter.mpr ⟨mem_univ _,hec⟩),sub_self]
    have hc (v) (hv : ∃ e ∈ star g v, y e = c) : z v = z s := by
      obtain ⟨e,he,hc⟩ := hv
      have hw : U s e = w := same_bit _ _ (by simpa [w] using hc)
      have ht := h.connects hg hl hh s w f hk v e he hw
      cases hv : z v <;> cases hs : z s <;> simp [f,hv,hs] at ht ⊢
    exact fun u v hu hv => (hc u hu).trans (hc v hv).symm
  · intro c
    by_contra! hn
    have hi (i : Fin 4) : y (p s i) ≠ c := hn _ ((hp s).2.1 ▸ mem_image_of_mem _ (mem_univ i))
    have hj (i : Fin 4) : U s (p s i) = U s (p s 0) := by
      apply same_bit
      exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ (hi i) (hi 0)
    have hs := (h s).2 s
    rw [if_pos rfl,turn,marks,hj 2,hj 1,CharTwo.add_self_eq_zero,
      mul_zero,add_zero] at hs
    exact zero_ne_one hs
  intro v hv hy e he'
  have hf := star_flat hh (h s).1 v (d := d) (by rw [(h s).2,if_neg hv]) (he v hy) e he'
  simp [y,paintBit,hf,(hp v).2.2.1]

#print axioms three_live
end
end RailBridge.Turns
