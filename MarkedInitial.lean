import MarkedTriples
import DegreeParity
import MarkedAtoms

/-!
# From ordered stars to the ports of a degree block

Remove the four edges at the root. Keep their labels as four external incidences.
The two incidences of each other edge keep their local order.
-/

namespace RailBridge.Paired
open Finset CutParityLaw
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}

abbrev InsideEdge (g : E → Option V × Option V) := {e : E // e ∉ star g none}

/-- Incidences keep the edge index in the input graph. -/
structure PinOrder (g : E → Option V × Option V) (p : V → Fin 4 → E) (r : Fin 4 → E)
    (u : Fin 4 → V × Fin 4) (e : InsideEdge g → (V × Fin 4) × V × Fin 4) : Prop where
  external : ∀ j, p (u j).1 (u j).2 = r j
  edges : ∀ b, p (e b).1.1 (e b).1.2 = b.val ∧ p (e b).2.1 (e b).2.2 = b.val
  ends : ∀ b, g b.val = (some (e b).1.1,some (e b).2.1)

omit [Fintype V] in
theorem socket_of_star (hp : Orders g p) {a : E} {i : V} (ha : a ∈ star g (some i)) :
    ∃ d : V × Fin 4, p d.1 d.2 = a ∧ d.1 = i := by
  rw [← (hp i).2] at ha
  obtain ⟨j,_,hj⟩ := mem_image.mp ha
  exact ⟨(i,j),hj,rfl⟩

omit [Fintype V] in
theorem pins_of_orders (hp : Orders g p) (hr : Ports g r) (hl : ∀ b, (g b).1 ≠ (g b).2) :
    ∃ u e, PinOrder g p r u e := by
  have hu (j) : ∃ d : V × Fin 4, p d.1 d.2 = r j := by
    have h : r j ∈ star g none := by rw [← hr.2]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨i,hi⟩ : ∃ i, r j ∈ star g (some i) := by
      cases hx : g (r j) with
      | mk a b =>
        cases a <;> cases b <;> simp [star,hx] at h ⊢
    obtain ⟨d,he,_⟩ := socket_of_star hp hi
    exact ⟨d,he⟩
  have he (b : InsideEdge g) : ∃ d : (V × Fin 4) × V × Fin 4,
      (p d.1.1 d.1.2 = b.val ∧ p d.2.1 d.2.2 = b.val) ∧
      g b.val = (some d.1.1,some d.2.1) := by
    have h := b.property
    have hn := hl b.val
    obtain ⟨a,c,hac,hg⟩ : ∃ a c, a ≠ c ∧ g b.val = (some a,some c) := by
      cases hx : g b.val with
      | mk a c =>
        cases a <;> cases c <;> simp [star,hx] at h hn ⊢
        exact hn
    obtain ⟨s,hs,ha⟩ := socket_of_star hp
      (show b.val ∈ star g (some a) by simp [star,hg,hac.symm])
    obtain ⟨t,ht,hc⟩ := socket_of_star hp
      (show b.val ∈ star g (some c) by simp [star,hg,hac])
    exact ⟨(s,t),⟨hs,ht⟩,by simp [ha,hc,hg]⟩
  choose u h1 using hu
  choose e h2 h3 using he
  exact ⟨u,e,h1,h2,h3⟩

variable {u : Fin 4 → V × Fin 4} {e : InsideEdge g → (V × Fin 4) × V × Fin 4}

omit [Fintype V] in
theorem Orders.incident (hp : Orders g p) (a : V × Fin 4) :
    p a.1 a.2 ∈ star g (some a.1) := by
  rw [← (hp a.1).2]
  exact mem_image_of_mem _ (mem_univ _)

omit [Fintype V] in
theorem PinOrder.root (h : PinOrder g p r u e) (hp : Orders g p) (hr : Ports g r) (j) :
    g (r j) = (some (u j).1,none) ∨ g (r j) = (none,some (u j).1) := by
  have h1 := hp.incident (u j)
  rw [h.external] at h1
  have h2 : r j ∈ star g none := by rw [← hr.2]; exact mem_image_of_mem _ (mem_univ _)
  cases hx : g (r j) with
  | mk a b =>
    cases a <;> cases b <;> simp [star,hx] at h1 h2 ⊢ <;> exact h1

omit [Fintype V] in
theorem PinOrder.once (h : PinOrder g p r u e) (hp : Orders g p) (hr : Ports g r)
    (hl : ∀ b, (g b).1 ≠ (g b).2) : Function.Bijective (pinList u e) := by
  have read (x) : p (pinList u e x).1 (pinList u e x).2 =
      Sum.elim r (fun t : InsideEdge g × Bool => t.1.val) x := by
    rcases x with j|⟨b,_|_⟩
    · exact h.external j
    · exact (h.edges b).1
    · exact (h.edges b).2
  have he (b : InsideEdge g) : (e b).1.1 ≠ (e b).2.1 := by
    simpa [h.ends b] using hl b.val
  have hro (j) : r j ∈ star g none := by rw [← hr.2]; exact mem_image_of_mem _ (mem_univ _)
  constructor
  · intro x y heq
    have hx := read x
    rw [heq,read] at hx
    rcases x with i|⟨a,b⟩ <;> rcases y with j|⟨c,d⟩
    · exact congrArg Sum.inl (hr.1 hx.symm)
    · change c.val = r i at hx
      exact (c.property (hx.symm ▸ hro i)).elim
    · change r j = a.val at hx
      exact (a.property (hx ▸ hro j)).elim
    have hac : a = c := Subtype.ext hx.symm
    subst c
    cases b <;> cases d
    · rfl
    · exact (he a (congrArg Prod.fst heq)).elim
    · exact (he a (congrArg Prod.fst heq.symm)).elim
    · rfl
  rintro ⟨v,t⟩
  let k := p v t
  have hk : k ∈ star g (some v) := hp.incident (v,t)
  have eq (x) (hv : (pinList u e x).1 = v) (he : Sum.elim r
      (fun a : InsideEdge g × Bool => a.1.val) x = k) : pinList u e x = (v,t) := by
    have ht := read x
    rw [hv,he] at ht
    exact Prod.ext hv ((hp v).1 ht)
  by_cases hb : k ∈ star g none
  · rw [← hr.2] at hb
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    refine ⟨.inl j,eq _ ?_ hj⟩
    change (u j).1 = v
    rw [← hj] at hk
    rcases h.root hp hr j with hj|hj <;> simpa [star,hj] using hk
  let b : InsideEdge g := ⟨k,hb⟩
  have hw : g k = _ := h.ends b
  have hh : (e b).1.1 = v ∨ (e b).2.1 = v := by
    simp [star,hw] at hk
    exact or_iff_not_imp_left.mpr fun h => by simpa [h] using hk
  rcases hh with h1|h2
  · exact ⟨.inr (b,false),eq _ h1 rfl⟩
  · exact ⟨.inr (b,true),eq _ h2 rfl⟩

#print axioms PinOrder.once

end
end RailBridge.Paired

/-!
# Cut sizes of the graph after removal of the root

Each internal cut counts its incident root ports.
Thus the simple graph assumptions imply the hypotheses for the split graph.
-/

namespace RailBridge.Paired
open Finset CutParityLaw
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}
    {u : Fin 4 → V × Fin 4} {e : InsideEdge g → (V × Fin 4) × V × Fin 4}

omit [Fintype V] in
theorem PinOrder.injective (h : PinOrder g p r u e) (hp : Orders g p) (hr : Ports g r)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1) :
    Function.Injective (Prod.fst ∘ u) := by
  intro i j hij
  have both (k) : r k ∈ star g none ∩ star g (some (u k).1) := by
    rcases h.root hp hr k with ha | ha <;> simp [star,ha]
  have h1 := both i
  change (u i).1 = (u j).1 at hij
  rw [hij] at h1
  exact hr.1 (card_le_one.mp (hs none (some (u j).1) (by simp)) _ h1 _ (both j))

omit [Fintype V] in
theorem PinOrder.outlet_eq (h : PinOrder g p r u e) (hp : Orders g p) (hr : Ports g r)
    (f : V → Bool) :
    outlet (lower e) (Prod.fst ∘ u) f = boundary g (Option.elim' false f) := by
  rw [outlet, boundary, ← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ star g none),add_comm]
  congr 1
  · let a : Fin 4 → {x : E // x ∈ star g none} := fun j =>
      ⟨r j, by rw [← hr.2]; exact mem_image_of_mem _ (mem_univ _)⟩
    have ha : Function.Bijective a := by
      refine ⟨fun i j h => hr.1 (congrArg Subtype.val h),fun b => ?_⟩
      have hb : b.val ∈ univ.image r := by rw [hr.2]; exact b.property
      obtain ⟨j,_,hj⟩ := mem_image.mp hb
      exact ⟨j,Subtype.ext hj⟩
    letI : Fintype {x : E // x ∈ star g none} := Subtype.fintype (fun x => x ∈ star g none)
    refine sum_bij (fun i _ => a i) (fun _ _ => mem_univ _) (fun _ _ _ _ he => ha.1 he)
      (fun b _ => ?_) (fun j _ => ?_)
    · obtain ⟨j,hj⟩ := ha.2 b
      exact ⟨j,mem_univ _,hj⟩
    dsimp only [a]
    rcases h.root hp hr j with ha|ha <;> rw [ha] <;>
      simp only [Function.comp_apply,Option.elim'_some,Option.elim'_none] <;>
      cases f (u j).1 <;> rfl
  · unfold crossing
    refine sum_congr rfl fun b _ => ?_
    rw [h.ends]
    simp [jump,lower]

omit [Fintype V] in
theorem PinOrder.regular (h : PinOrder g p r u e) (hp : Orders g p) (hr : Ports g r)
    (hg : Quartic g) (hl : ∀ b, (g b).1 ≠ (g b).2) :
    RegularShore (lower e) (Prod.fst ∘ u) := by
  constructor
  · intro b
    simpa [lower,h.ends] using hl b.val
  · intro v f hf
    rw [h.outlet_eq hp hr]
    have he : Option.elim' false f = fun t => decide (t = some v) := by
      funext t
      apply Bool.eq_iff_iff.mpr
      cases t <;> simp [hf]
    rw [he]
    simpa [star,card_filter,boundary,jump,ite_not] using hg.degree (some v)
  · intro f hf
    obtain ⟨v,hv⟩ := hf
    rw [h.outlet_eq hp hr]
    exact hg.cuts _ ⟨some v,none,by simp [hv]⟩

theorem PinOrder.strict (h : PinOrder g p r u e) (hp : Orders g p) (hr : Ports g r)
    (hc : SixCuts g) (f : V → Bool)
    (h2 : 2 ≤ (univ.filter fun i => f i = true).card) (hf : ∃ i, f i = false) :
    4 < outlet (lower e) (Prod.fst ∘ u) f := by
  rw [h.outlet_eq hp hr]
  let T := (univ.filter fun i => f i = true).image (@some V)
  have ht : 2 ≤ T.card := by
    rw [show T.card = _ from card_image_of_injective _ (Option.some_injective V)]
    exact h2
  obtain ⟨i,hi⟩ := hf
  have hl : 2 ≤ Tᶜ.card :=
    one_lt_card.mpr ⟨none,by simp [T],some i,by simp [T,hi],by simp⟩
  have he : Option.elim' false f = fun v => decide (v ∈ T) := by
    funext v
    cases v <;> simp [T]
  rw [he]
  exact lt_of_lt_of_le (by decide : 4 < 6) (hc T ht hl)

#print axioms PinOrder.strict

end
end RailBridge.Paired

/-!
# Initial edge distributions on a simple degree block

The split graph supplies the probability at each mark.
The order of the root edges determines which other probabilities it supplies.
-/

namespace RailBridge.Paired
open Finset CutParityLaw
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}
    {u : Fin 4 → V × Fin 4} {e : InsideEdge g → (V × Fin 4) × V × Fin 4}

def rootRate (r : Fin 4 → E) (j : Fin 4) (x : E → ZMod 2) : ℝ :=
  flag (x (r 0) + x (r j))

def Grounded (g : E → Option V × Option V) (a : E) (L : SampleMean E) : Prop :=
  ∀ e ∉ star g none, L (fun x => flag (x e + x a)) = 2/3

def InitialRates (g : E → Option V × Option V) (p : V → Fin 4 → E) (r : Fin 4 → E)
    (a b c : ℝ) : Prop :=
  ∃ L, Samples g L ∧ MarkTarget p L ∧ Grounded g (r 0) L ∧
    L (rootRate r 1) = a ∧
    L (rootRate r 2) = b ∧ L (rootRate r 3) = c

theorem PinOrder.read (h : PinOrder g p r u e) (hp : Orders g p) (hr : Ports g r)
    (hl : ∀ b, (g b).1 ≠ (g b).2) (k : Fin 3)
    (X : InsideEdge g ⊕ V ⊕ ↥(activeRoot k) → Bool)
    (he : ∀ v, Even ((univ.filter fun a => dartSite (splitEdges u e k) a = v ∧ X a.1 = true).card)) :
    ∃ x, Legal g x ∧
      (∀ v, apart (p v) x = if X (.inr (.inl v)) then 1 else 0) ∧
      (∀ b : InsideEdge g, flag (x b.val + x (r 0)) = if X (.inl b) then 1 else 0) ∧
      (∀ j, j ∉ activeRoot k → rootRate r j x = 0) ∧
      ∀ j : ↥(activeRoot k), rootRate r j.val x = if X (.inr (.inr j)) then 1 else 0 := by
  have hpin := h.once hp hr hl
  obtain ⟨t,q,hoff,hon,hq,hb,ht,hv,hmark⟩ := split_readout hpin k X he
  let Y (a : E) := if ha : a ∈ star g none then t (Function.invFun r a) else X (.inl ⟨a,ha⟩)
  have yr (j) : Y (r j) = t j := by
    have hj : r j ∈ star g none := by rw [← hr.2]; exact mem_image_of_mem _ (mem_univ _)
    simp [Y,hj,Function.leftInverse_invFun hr.1 j]
  have yi (b : InsideEdge g) : Y b.val = X (.inl b) := by simp [Y,b.property]
  have yp (v j) : Y (p v j) = q v j := by
    suffices ∀ t : V × Fin 4, Y (p t.1 t.2) = q t.1 t.2 from this (v,j)
    intro a
    obtain ⟨i,rfl⟩ := hpin.2 a
    rcases i with i|⟨b,_|_⟩
    · simp [pinList,h.external,yr,hq]
    · simp [pinList,(h.edges b).1,yi,(hb b).1]
    · simp [pinList,(h.edges b).2,yi,(hb b).2]
  let x (a : E) : ZMod 2 := (Y a).toNat
  have zero (f : Fin 4 → Bool) (hf : Even (∑ i, (f i).toNat)) :
      ∑ i, ((f i).toNat : ZMod 2) = 0 := by
    rw [← Nat.cast_sum]
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_iff_two_dvd.mp hf)
  have h0 := hoff 0 (by fin_cases k <;> decide)
  have edge (j) : rootRate r j x = if t j then 1 else 0 := by
    simp only [rootRate,x,yr,h0]
    cases t j <;> norm_num [flag]
  refine ⟨x,fun a => ?_,fun v => ?_,fun b => ?_,fun j hj => ?_,fun j => ?_⟩
  · cases a with
    | none =>
      rw [← hr.2,sum_image hr.1.injOn]
      simpa only [x,yr] using zero t ht
    | some v =>
      rw [← (hp v).2,sum_image (hp v).1.injOn]
      simpa only [x,yp] using zero _ (hv v)
  · simp only [← hmark v,apart,state,x,yp]
    cases q v 0 <;> cases q v 1 <;> norm_num [flag,CharTwo.add_self_eq_zero]
  · simp only [x,yi,yr,h0]
    cases X (.inl b) <;> norm_num [flag]
  · simp [edge,hoff j hj]
  · rw [edge,hon]

theorem initial_split (hp : Orders g p) (hr : Ports g r)
    (hg : Quartic g) (hl : ∀ b, (g b).1 ≠ (g b).2)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    (hc : SixCuts g) (k : Fin 3) :
    ∃ L, Samples g L ∧ MarkTarget p L ∧ Grounded g (r 0) L ∧
      ∀ j, L (rootRate r j) = if j ∈ activeRoot k then 2/3 else 0 := by
  obtain ⟨u,e,h⟩ := pins_of_orders hp hr hl
  obtain ⟨I,hI,w,Y,hw,ht,hv,hm⟩ := split_law (h.once hp hr hl) (h.injective hp hr hs)
    (h.regular hp hr hg hl) (h.strict hp hr hc) k
  choose x hx ha hi hoff hon using fun i => h.read hp hr hl k (Y i) (hv i)
  let L : SampleMean E := ∑ i, w i • LinearMap.proj (x i)
  have he (f) : L f = ∑ i, w i * f (x i) := by
    simp [L,LinearMap.sum_apply]
  refine ⟨L, ⟨I,hI,w,x,hw,ht,hx,he⟩, ?_,?_,fun j => ?_⟩
  · intro v
    rw [he]
    simp_rw [ha,mul_ite,mul_one,mul_zero]
    exact hm (.inr (.inl v))
  · intro a hne
    let b : InsideEdge g := ⟨a,hne⟩
    change L (fun x => flag (x b.val + x (r 0))) = _
    rw [he]
    simp_rw [hi,mul_ite,mul_one,mul_zero]
    exact hm (.inl b)
  rw [he]
  split
  next hj =>
    have hi (i) : rootRate r j (x i) = if Y i (.inr (.inr ⟨j,hj⟩)) then 1 else 0 :=
      hon i ⟨j,hj⟩
    simp_rw [hi,mul_ite,mul_one,mul_zero]
    exact hm _
  next hj => simp [fun i => hoff i j hj]

#print axioms initial_split

end
end RailBridge.Paired

/-!
# Four initial root laws

The split graph supplies the three probabilities of separation from port zero.
Their values give the distribution of the four states.
Two choices of the active ports give each required midpoint.
-/

namespace RailBridge.Paired
open Finset CutParityLaw
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {p : V → Fin 4 → E} {r : Fin 4 → E}
    {L : SampleMean E} {s : BitState}

omit [Fintype V] [DecidableEq E] in
theorem InitialRates.half {a b c d e f : ℝ} (h : InitialRates g p r a b c)
    (k : InitialRates g p r d e f) :
    InitialRates g p r ((a+d)/2) ((b+e)/2) ((c+f)/2) := by
  obtain ⟨A,ha,hm,hga,ha1,ha2,ha3⟩ := h
  obtain ⟨B,hb,hn,hgb,hb1,hb2,hb3⟩ := k
  let M : SampleMean E := (1/2 : ℝ) • (A+B)
  have avg (f) : M f = (A f + B f)/2 := by simp [M]; ring
  refine ⟨M,?_,fun v => ?_,?_,by rw [avg,ha1,hb1],by rw [avg,ha2,hb2],by rw [avg,ha3,hb3]⟩
  · obtain ⟨I,hI,w,x,hw,hs,hx,he⟩ := ha
    obtain ⟨J,hJ,z,y,hz,ht,hy,hf⟩ := hb
    refine ⟨I ⊕ J,inferInstance,(fun a => Sum.elim w z a / 2),Sum.elim x y,?_,?_,?_,?_⟩
    · rintro (i|j)
      · exact div_nonneg (hw i) (by norm_num)
      · exact div_nonneg (hz j) (by norm_num)
    · simp [Fintype.sum_sum_type,← sum_div,hs,ht]
    · rintro (i|j)
      · exact hx _
      · exact hy _
    · intro φ
      rw [avg,he,hf,add_div,Fintype.sum_sum_type, sum_div, sum_div]
      congr 1 <;> refine sum_congr rfl fun _ _ => ?_ <;> simp <;> ring
  · rw [avg,hm,hn]; norm_num
  intro i hi
  rw [avg,hga i hi,hgb i hi]; norm_num

omit [Fintype V] in
theorem rates_states (hr : Ports g r) (hl : Samples g L) :
    L (rootRate r 1) = L (hit r (1,0)) + L (hit r (1,1)) ∧
    L (rootRate r 2) = L (hit r (0,1)) + L (hit r (1,1)) ∧
    L (rootRate r 3) = L (hit r (0,1)) + L (hit r (1,0)) ∧
    L (hit r (0,0)) + L (hit r (0,1)) + L (hit r (1,0)) + L (hit r (1,1)) = 1 := by
  have h3 (x) (hx : Legal g x) : rootRate r 3 x = otherPair r true x := by
    have h := hx none
    rw [← hr.2,sum_image hr.1.injOn,Fin.sum_univ_four] at h
    have ht : ∀ a b c d : ZMod 2, a+b+c+d=0 → a+d=a+c+(a+b) := by decide
    exact congrArg flag (ht _ _ _ _ h)
  have eq (x) (hx : Legal g x) :
      rootRate r 1 x = hit r (1,0) x + hit r (1,1) x ∧
      rootRate r 2 x = hit r (0,1) x + hit r (1,1) x ∧
      rootRate r 3 x = hit r (0,1) x + hit r (1,0) x ∧
      hit r (0,0) x + hit r (0,1) x + hit r (1,0) x + hit r (1,1) x = 1 := by
    rw [h3 x hx,show rootRate r 1 x = flag (state r x).1 from rfl,
      show rootRate r 2 x = flag (state r x).2 from rfl]
    simp only [otherPair,hit,if_true]
    generalize state r x = y
    obtain ⟨a,b⟩ := y
    rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
      simp only [Prod.mk.injEq] <;> simp [flag,CharTwo.add_self_eq_zero]
  simp only [← map_add]
  refine ⟨hl.congr fun x hx => (eq x hx).1,hl.congr fun x hx => (eq x hx).2.1,
    hl.congr fun x hx => (eq x hx).2.2.1,?_⟩
  exact (hl.congr (t := fun _ => 1) (fun x hx => (eq x hx).2.2.2)).trans (hl.const _)

omit [Fintype V] in
theorem InitialRates.target (hr : Ports g r)
    (h : InitialRates g p r ((2 - flag s.1)/3) ((2 - flag s.2)/3) ((2 - flag (s.1+s.2))/3)) :
    ∃ M : SampleMean E, Samples g M ∧ MarkTarget p M ∧ RootTarget r s M ∧ Grounded g (r 0) M := by
  obtain ⟨M,hM,hp,hg,h1,h2,h3⟩ := h
  refine ⟨M,hM,hp,fun a => ?_,hg⟩
  obtain ⟨h4,h5,h6,h7⟩ := rates_states hr hM
  rw [h4] at h1
  rw [h5] at h2
  rw [h6] at h3
  obtain ⟨i,j⟩ := s
  obtain ⟨k,l⟩ := a
  rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
    rcases bit_cases k with rfl|rfl <;> rcases bit_cases l with rfl|rfl <;>
    simp only [Prod.mk.injEq] <;> simp [flag,CharTwo.add_self_eq_zero] at h1 h2 h3 h7 ⊢ <;> linarith only [h1,h2,h3,h7]

/-- Each double transposition preserves the split into pairs. -/
def firstPort : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]]

theorem firstPort_zero : ∀ k, firstPort k 0 = k := by decide

theorem firstPort_injective (j : Fin 4) : Function.Injective (firstPort j) := by
  exact fun {_ _} h => (show ∀ t i k, firstPort t i = firstPort t k → i = k by decide) j _ _ h

theorem firstPort_image : ∀ t, univ.image (firstPort t) = univ := by decide

theorem cutState_firstPort (x : Fin 4 → Bool) (h : Even (∑ i, (x i).toNat)) (k : Fin 4) :
    cutState (x ∘ firstPort k) = cutState x := by
  have key : ∀ a b c d : Bool, Even (∑ i, (![a,b,c,d] i).toNat) →
      ∀ j, cutState (![a,b,c,d] ∘ firstPort j) = cutState ![a,b,c,d] := by decide
  have hx : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
  have hh := key (x 0) (x 1) (x 2) (x 3)
  rw [hx] at hh
  exact hh h k

omit [Fintype V] in
private theorem port_state (hr : Ports g r) (j : Fin 4) {x : E → ZMod 2} (hx : Legal g x) :
    state (r ∘ firstPort j) x = state r x := by
  have hz := hx none
  rw [← hr.2,sum_image hr.1.injOn,Fin.sum_univ_four] at hz
  have aux : ∀ a b c d : ZMod 2, a+b+c+d=0 →
      a+b=c+d ∧ a+c=b+d := by decide
  obtain ⟨h₁,h₂⟩ := aux _ _ _ _ hz
  fin_cases j <;> simp [state, firstPort] <;>
    constructor <;> first | exact add_comm _ _ | exact h₁.symm | exact h₂.symm |
      exact (add_comm _ _).trans h₁.symm | exact (add_comm _ _).trans h₂.symm

omit [Fintype V] in
private theorem port_mean (hr : Ports g r)
    (h : ∀ t, Ports g t → ∃ L : SampleMean E,
      Samples g L ∧ MarkTarget p L ∧ RootTarget t s L ∧ Grounded g (t 0) L) :
    ∃ L : SampleMean E, Samples g L ∧ MarkTarget p L ∧ RootTarget r s L ∧
      PortSeparation g r L := by
  have perm (j : Fin 4) : Ports g (r ∘ firstPort j) := by
    refine ⟨hr.1.comp (firstPort_injective j),?_⟩
    rw [← image_image,firstPort_image,hr.2]
  choose L hl hm ht he using fun j => h _ (perm j)
  let M : SampleMean E := (1/4 : ℝ) • ∑ j, L j
  have avg (f) : M f = (∑ j, L j f)/4 := by simp [M,LinearMap.sum_apply]; ring
  refine ⟨M,?_,?_,?_,?_⟩
  · choose I hI w x hw hw1 hx hu using hl
    refine ⟨Σ j, I j,inferInstance,fun a => w a.1 a.2 / 4,fun a => x a.1 a.2,
      fun a => div_nonneg (hw _ _) (by norm_num),?_,fun a => hx _ _,?_⟩
    · rw [Fintype.sum_sigma]
      norm_num [← sum_div,hw1]
    intro f
    rw [avg,Fintype.sum_sigma,sum_div]
    apply sum_congr rfl
    intro j _
    rw [hu,sum_div]
    exact sum_congr rfl fun i _ => by ring
  · intro v
    rw [avg]
    norm_num [fun j => hm j v]
  · intro a
    have ha (j) : L j (hit r a) = if a = s then 0 else 1/3 :=
      ((hl j).congr fun _ hx => by unfold hit; rw [port_state hr j hx]).trans (ht j a)
    rw [avg]
    norm_num [ha]
    split <;> norm_num
  intro e hne j
  let f (x : E → ZMod 2) := flag (x e + x (r j))
  have hv : L j f = 2/3 := by
    have h0 : (r ∘ firstPort j) 0 = r j := congrArg r (firstPort_zero j)
    simpa only [h0] using he j e hne
  have hn (i) (_ : i ∈ (univ : Finset (Fin 4))) : 0 ≤ L i f := by
    rw [← (hl i).const 0]
    apply (hl i).mono
    intro x _
    unfold f flag
    split <;> norm_num
  have he' := single_le_sum (f := fun i => L i f) hn (mem_univ j)
  change 1/6 ≤ M f
  rw [avg]
  linarith only [he',hv]

/-- The local bounds hold on each simple quartic graph with six edges on each proper cut. -/
theorem atomic_local (hr : Ports g r) (hg : Quartic g) (hl : ∀ b, (g b).1 ≠ (g b).2)
    (hs : ∀ a b, a ≠ b → (star g a ∩ star g b).card ≤ 1)
    (hc : SixCuts g) (hp : Orders g p) (s : BitState) :
    LocalLaw g p r s := by
  refine local_law hr (fun q hq => port_mean hr ?_) hp
  intro r hr
  apply InitialRates.target hr
  have hA : InitialRates g q r (2/3) (2/3) (2/3) := by
    obtain ⟨M,hM,hm,hgM,he⟩ := initial_split hq hr hg hl hs hc 0
    refine ⟨M,hM,hm,hgM,?_,?_,?_⟩ <;> rw [he,if_pos (by decide)]
  have hB : InitialRates g q r (2/3) 0 (2/3) := by
    obtain ⟨M,hM,hm,hgM,he⟩ := initial_split hq hr hg hl hs hc 1
    exact ⟨M,hM,hm,hgM,(he _).trans (if_pos (by decide)),(he _).trans (if_neg (by decide)),
      (he _).trans (if_pos (by decide))⟩
  have hC : InitialRates g q r (2/3) (2/3) 0 := by
    obtain ⟨M,hM,hm,hgM,he⟩ := initial_split hq hr hg hl hs hc 2
    exact ⟨M,hM,hm,hgM,(he _).trans (if_pos (by decide)),(he _).trans (if_pos (by decide)),
      (he _).trans (if_neg (by decide))⟩
  have hD : InitialRates g q r 0 (2/3) (2/3) := by
    let t : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have hi : Ports g (r ∘ t) := by
      refine ⟨hr.1.comp t.injective,?_⟩
      rw [← image_image,show univ.image t = univ from
        eq_univ_of_forall fun i => mem_image.mpr ⟨t.symm i,mem_univ _,Equiv.apply_symm_apply _ _⟩,
        hr.2]
    obtain ⟨M,hM,hm,hgM,he⟩ := initial_split hq hi hg hl hs hc 1
    exact ⟨M,hM,hm,hgM,(he 2).trans (if_neg (by decide)),(he 1).trans (if_pos (by decide)),
      (he 3).trans (if_pos (by decide))⟩
  obtain ⟨a,b⟩ := s
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl
  · simpa [flag] using hA
  · convert hB.half hC using 1 <;> norm_num [flag]
  · convert hD.half hC using 1 <;> norm_num [flag]
  · convert hB.half hD using 1 <;> simp [flag,CharTwo.add_self_eq_zero] <;> norm_num

#print axioms atomic_local

end
end RailBridge.Paired
