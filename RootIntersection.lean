import CycleResidue
import EulerBasis
import RootColorings
import MarkedRows
import PriceSplice
import MarkedIsolation

/-!
# Two cycle sets with an even intersection after root deletion

The count uses ordered pairs. A residue of two modulo four
permits a specified comparison at one endpoint of the repair edge.
-/

namespace RailBridge.Paired
open Finset Binary Turns
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  {g : E → Option V × Option V}

/-- Binary cycle sets that avoid the root. -/
def rootCycles (g : E → Option V × Option V) : Submodule 𝔽 (E → 𝔽) where
  carrier := {x | Flow g x ∧ ∀ e ∈ star g none, x e = 0}
  zero_mem' := ⟨fun _ => by simp,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,h₁⟩ ⟨hy,h₂⟩
    refine ⟨fun f => ?_,fun e he => by simp [h₁ e he,h₂ e he]⟩
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hx f,hy f,add_zero]
  smul_mem' := by
    rintro c x ⟨hx,h₁⟩
    refine ⟨fun f => ?_,fun e he => by simp [h₁ e he]⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hx f,mul_zero]

/-- Count ordered pairs of root-free cycles whose intersection has even degrees. -/
def intersectionCount (g : E → Option V × Option V) : ℕ :=
  ∑ x : rootCycles g, ∑ y : rootCycles g,
    if Flow g (fun e => x.val e * y.val e) then 1 else 0

omit [DecidableEq E] in
/-- A change with zero bits at the root is a flow exactly when
it is a flow on the graph after root deletion. -/
theorem interior_flow (o : V) (x : E → 𝔽) (hx : ∀ e ∈ star g none, x e = 0) :
    Flow (interior g o) x ↔ Flow g x := by
  have he (v : V) : ∑ e ∈ star (interior g o) v, x e = ∑ e ∈ star g (some v), x e := by
    rw [star,sum_filter,star,sum_filter]
    apply sum_congr rfl
    intro e _
    have hz := hx e
    rcases hd : g e with ⟨_|u,_|w⟩ <;> simp [star,hd,interior] at hz ⊢ <;> simp_all
  rw [flow_stars,flow_stars]
  refine ⟨fun h v => ?_,fun h v => (he v).trans (h _)⟩
  cases v with
  | none => exact sum_eq_zero hx
  | some v => exact (he v).symm.trans (h _)

theorem interior_card (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    (univ \ star g none).card = 2 * (Fintype.card V - 1) := by
  have he := four_count hg hl
  have hc := card_sdiff_add_card_eq_card (subset_univ (star g none))
  rw [card_univ,hg.degree] at hc
  rw [Fintype.card_option] at he
  omega

/-- The dimension of the cycle space after root deletion is the number of other vertices less one. -/
theorem root_cycle_card (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (o : V) :
    Fintype.card (rootCycles g) = 2 ^ (Fintype.card V - 1) := by
  let D := star g none
  have hj : (Uniform.clusters (interior g o) (univ \ D) univ).parts.card = 1 := by
    apply (Uniform.joins_iff ⟨o,mem_univ _⟩).mp
    intro u _ v _ b hb
    apply interior_connected hg o b _ u v
    intro e _
    by_cases hd : e ∈ D
    · rcases h : g e with ⟨_|a,_|a'⟩ <;> simp [D,star,h,interior] at hd ⊢
    exact hb e (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hd⟩,Uniform.mem_inside.mpr
      ⟨mem_univ _,mem_univ _⟩⟩)
  have hc := Uniform.binary_count (interior g o) D
  rw [hj,interior_card hg hl] at hc
  have he : Fintype.card (rootCycles g) =
      (univ.filter fun x : E → 𝔽 => (∀ f, ∑ e, x e * Binary.diff (interior g o) f e = 0) ∧
        ∀ e ∈ D, x e = 0).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivProp ?_)
    funext x
    apply propext
    rw [mem_filter]
    exact ⟨fun hx => ⟨mem_univ _,(interior_flow o x hx.2).mpr hx.1,hx.2⟩,
      fun hx => ⟨(interior_flow o x hx.2.2).mp hx.2.1,hx.2.2⟩⟩
  rw [he]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ Fintype.card V from by positivity)
  rw [← pow_add]
  have hh : Fintype.card V - 1 + Fintype.card V = 2 * (Fintype.card V - 1) + 1 := by
    have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨o⟩)
    omega
  rw [hh]
  exact hc

private def reducedBorder (g : E → Option V × Option V) (o : V) (z : E → 𝔽) (v : Rest o) :=
  ∑ e ∈ star g (some v.val), z e

private def commonBorder (g : E → Option V × Option V) (o : V) (x y : rootCycles g) :=
  reducedBorder g o fun e => x.val e * y.val e

omit [DecidableEq E] in
private theorem border_zero (o : V) {x : E → 𝔽} (hz : ∀ e ∈ star g none, x e = 0) :
    reducedBorder g o x = 0 ↔ Flow g x := by
  refine ⟨fun he => fill_star g x (some o) ?_,fun h => funext fun v => flow_stars.mp h _⟩
  rintro (_|v) hv
  · exact sum_eq_zero hz
  · exact congrFun he ⟨v,by simpa using hv⟩

omit [DecidableEq E] [Fintype V] in
private theorem reduced_add (g : E → Option V × Option V) (o : V) (x y : E → 𝔽) :
    reducedBorder g o (x+y) = reducedBorder g o x + reducedBorder g o y := by
  funext v
  simp [reducedBorder,sum_add_distrib]

omit [DecidableEq E] [Fintype V] in
private theorem reduced_mul (g : E → Option V × Option V) (o : V) (a : 𝔽) (x : E → 𝔽) :
    reducedBorder g o (a • x) = a • reducedBorder g o x := by
  funext v
  simp [reducedBorder,mul_sum]

private theorem common_count (g : E → Option V × Option V) (o : V) :
    pairCount (commonBorder g o) 0 = intersectionCount g := by
  unfold pairCount intersectionCount
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have he : commonBorder g o x y = 0 ↔ Flow g (fun e => x.val e * y.val e) :=
    border_zero o fun e he => by simp [x.property.2 _ he]
  simp only [he]

private theorem local_bits (hg : Quartic g) (o : V) (v : Rest o)
    (p : Fin 4 → E) (hi : Function.Injective p) (he : univ.image p = star g (some v.val)) :
    ∃ a b : rootCycles g → 𝔽, (∀ x y, a (x+y) = a x + a y) ∧
      (∀ x y, b (x+y) = b x + b y) ∧
      (∀ x y, a x * b y + a y * b x = commonBorder g o x y v) ∧
      ∀ x, a x = x.val (p 0) + x.val (p 1) := by
  choose q hq hq' using fun i => number_star _ (hg.degree i)
  let r (i : Option V) := if i = some v.val then p else q i
  have hr (i : Option V) : Function.Injective (r i) ∧ univ.image (r i) = star g i := by
    by_cases h : i = some v.val
    · subst i
      simpa [r] using And.intro hi he
    simpa [r,h] using And.intro (hq i) (hq' i)
  refine ⟨fun x => marks r (some v.val) x.val, fun x => Turns.turn r 0 (some v.val) x.val,
    ?_,?_,?_,?_⟩
  · intro x y
    simp [marks]
    ring
  · intro x y
    exact turn_add r _ _ _ _
  · intro x y
    rw [add_comm,mul_comm _ (Turns.turn _ _ _ _)]
    exact star_pairing hr 0 x.property.1 y.property.1 _
  · intro x
    simp [marks,r]

private theorem with_root_bits (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2)
    (o : V) (v : Rest o) (p : Fin 4 → E)
    (hi : Function.Injective p) (he : univ.image p = star g (some v.val))
    {e : E} (hev : e ∈ star g (some v.val)) (x₀ : E → 𝔽) (s : 𝔽) :
    ∃ x : rootCycles g, x.val (p 0) + x.val (p 1) = s ∧
      ∀ w, ∃ y : rootCycles g, ∃ t : 𝔽,
        reducedBorder g o ((x.val + x₀) * y.val + t • (Pi.single e 1 : E → 𝔽)) = w := by
  have hc : Fintype.card (rootCycles g) = Fintype.card (Rest o → 𝔽) := by
    rw [root_cycle_card hg hl o,Fintype.card_fun,ZMod.card]
    have hr' : Fintype.card (Rest o) = Fintype.card V - 1 := by
      change Fintype.card {z : V // ¬ z = o} = _
      rw [Fintype.card_subtype_compl]
      simp
    rw [hr']
  have hw : 4 < Fintype.card (rootCycles g) := by
    rw [root_cycle_card hg hl o]
    exact lt_of_lt_of_le (show 4 < 2^3 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
  let u := reducedBorder g o (Pi.single e 1)
  have hu : u v = 1 := by simp [u,reducedBorder,Pi.single_apply,hev]
  have hu' : u ≠ 0 := by
    intro h
    simp [h] at hu
  have ha (x y z : rootCycles g) :
      commonBorder g o (x+y) z = commonBorder g o x z + commonBorder g o y z := by
    funext i
    simp [commonBorder,reducedBorder,add_mul,sum_add_distrib]
  have hs (x y : rootCycles g) : commonBorder g o x y = commonBorder g o y x := by
    unfold commonBorder
    simp only [mul_comm]
  have hz (x : rootCycles g) : commonBorder g o x x = 0 := by
    have sq : ∀ z : 𝔽, z*z = z := by decide
    simp only [commonBorder,sq]
    exact (border_zero o x.property.2).mpr x.property.1
  obtain ⟨a,b,h₁,h₂,hp,hmarks⟩ := local_bits hg o v p hi he
  let D (y : rootCycles g) := reducedBorder g o (x₀ * y.val)
  have hd (x y : rootCycles g) : D (x+y) = D x + D y := by
    simp only [D,Submodule.coe_add,mul_add,reduced_add]
  have ht := prescribed_bit (commonBorder g o) a b hc ha hs h₁ h₂ hz hw
  have hcount : pairCount (commonBorder g o) 0 % 4 = 2 := by rwa [common_count]
  have hf : ∃ x, a x = s ∧ ∀ w, ∃ y, ∃ t : 𝔽, commonBorder g o x y - D y + t • u = w := by
    refine ht ?_ hcount u hu' (fun x y h => by rw [hp,h,hu]) (fun x y h => by rw [hp,h]; rfl) D hd s
    intro z hn
    obtain ⟨i,hn'⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hn
    obtain ⟨q,hq,hq'⟩ := number_star _ (hg.degree (some i.val))
    obtain ⟨c,d,hc',hd',hm,_⟩ := local_bits hg o i q hq hq'
    exact ⟨c,d,fun u => u i,hc',hd',fun _ _ => rfl,hm,(by decide : ∀ x : 𝔽, x ≠ 0 → x = 1) _ hn'⟩
  obtain ⟨x,hx,h⟩ := hf
  refine ⟨x,(hmarks x).symm.trans hx,fun w => ?_⟩
  obtain ⟨y,t,hy⟩ := h w
  refine ⟨y,t,?_⟩
  rw [reduced_add,reduced_mul,add_mul,reduced_add]
  have hh : ∀ a b : Rest o → 𝔽, a - b = a + b := by
    intro f k; funext i; exact CharTwo.sub_eq_add _ _
  rw [hh] at hy
  exact hy

private theorem repair_edge (hg : Quartic g) (o : V) {e : E} (he : e ∉ star g none)
    (x : E → 𝔽) (h : ∀ w, ∃ y : rootCycles g, ∃ t : 𝔽,
      reducedBorder g o (x * y.val + t • (Pi.single e 1 : E → 𝔽)) = w)
    (b : Bool) : Away g none (color (fun d => decide (x d = 1)) b ∪ {e}) := by
  intro f hf i j hi hj
  let z (v) : 𝔽 := (f v).toNat
  have hdiff (d : E) (hd : d ∉ star g none)
      (hx : decide (x d = 1) = b ∨ d = e) : Binary.diff g z d = 0 := by
    unfold Binary.diff
    apply sub_eq_zero.mpr
    have ha : (g d).1 ≠ none ∧ (g d).2 ≠ none ∨ (g d).1 = (g d).2 := by
      rcases h' : g d with ⟨_|a,_|a'⟩ <;> simp [star,h'] at hd ⊢
    rcases ha with ⟨h₁,h₂⟩ | heq
    · have hm : d ∈ color (fun d => decide (x d = 1)) b ∪ {e} := by simpa [color] using hx
      exact congrArg (fun u : Bool => (u.toNat : 𝔽)) (hf d hm h₁ h₂)
    rw [heq]
  have hall (d : E) (hd : d ∉ star g none) : Binary.diff g z d = 0 := by
    obtain ⟨y,t,hy⟩ := h (reducedBorder g o (Pi.single d 1))
    have hq : Flow g (x * y.val + t • (Pi.single e 1 : E → 𝔽) + Pi.single d 1) := by
      apply (border_zero o ?_).mp
      · rw [reduced_add,hy]
        funext i
        exact (by decide : ∀ a : 𝔽, a+a = 0) _
      · intro r hr
        have hr₁ : r ≠ e := by rintro rfl; contradiction
        have hr₂ : r ≠ d := by rintro rfl; contradiction
        simp [Pi.single_apply,hr₁,hr₂,y.property.2 r hr]
    have hm : ∑ i, (x i * y.val i) * Binary.diff g z i = 0 := by
      have hpt (i : E) : x i * y.val i * Binary.diff g z i =
          (if b then 0 else 1 : 𝔽) * (y.val i * Binary.diff g z i) := by
        by_cases hi : i ∈ star g none
        · simp [y.property.2 i hi]
        by_cases hx : decide (x i = 1) = b
        · simp [hdiff i hi (Or.inl hx)]
        have ha : x i = if b then 0 else 1 :=
          (by decide : ∀ a : 𝔽, ∀ t : Bool, decide (a = 1) ≠ t → a = if t then 0 else 1) _ _ hx
        rw [ha,mul_assoc]
      simp_rw [hpt]
      rw [← mul_sum,show ∑ i, y.val i * Binary.diff g z i = 0 from y.property.1 z,mul_zero]
    have hc := hq z
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,hm] at hc
    have ht : ∑ i, t * (Pi.single e 1 : E → 𝔽) i * Binary.diff g z i = 0 := by
      rw [sum_eq_single e]
      · simp [hdiff e he (Or.inr rfl)]
      · intro i _ hi
        simp [Pi.single_apply,hi]
      · simp
    rw [ht,zero_add,zero_add] at hc
    simpa [Pi.single_apply,ite_mul] using hc
  have hh (d : E) (_ : d ∈ (univ : Finset E)) :
      f (some (interior g o d).1) = f (some (interior g o d).2) := by
    rcases h' : g d with ⟨_|a,_|a'⟩ <;> simp [h',interior]
    have hh := hall d (by simp [star,h'])
    have hz := sub_eq_zero.mp hh
    simp only [h',z] at hz
    exact (by decide : ∀ i j : Bool, (i.toNat : 𝔽) = j.toNat → i = j) _ _ hz
  cases i <;> cases j <;> try contradiction
  exact interior_connected hg o (fun v => f (some v)) hh _ _

/-- The residue condition forces the four root edges to have distinct other ends. -/
theorem distinct_contacts (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2) (v : V) :
    (star g (some v) ∩ star g none).card ≤ 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨o,ho⟩ := exists_ne v
  apply card_le_one.mpr
  intro a ha b hb
  by_contra hab
  obtain ⟨ha,ha'⟩ := mem_inter.mp ha
  obtain ⟨hb,hb'⟩ := mem_inter.mp hb
  obtain ⟨p,hi,hp,h₀,h₁⟩ := order_marks _ (hg.degree _) ha hb hab
  obtain ⟨x,hx,_⟩ := with_root_bits hsize hg hl hr o ⟨v,ho.symm⟩ p hi hp ha 0 1
  rw [h₀,h₁,x.property.2 _ ha',x.property.2 _ hb',zero_add] at hx
  exact zero_ne_one hx

#print axioms distinct_contacts

/-- Translate the cycle space by any edge vector. This keeps the given degree parities.
A prescribed comparison at one endpoint still permits the same repair. -/
theorem one_repair_shift (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2)
    {e : E} (he : e ∉ star g none) {v : V} (hev : e ∈ star g (some v))
    {a b : E} (ha : a ∈ star g (some v)) (hb : b ∈ star g (some v)) (hne : a ≠ b)
    (s : Bool) (t₀ : E → 𝔽) :
    ∃ x : rootCycles g,
      let z := fun d => decide ((x.val + t₀) d = 1)
      (z a ^^ z b) = s ∧ ∀ i, Away g none (color z i ∪ {e}) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨o,ho⟩ := exists_ne v
  obtain ⟨p,hi,hp,h₀,h₁⟩ := order_marks _ (hg.degree _) ha hb hne
  obtain ⟨x,hbit,hs⟩ := with_root_bits hsize hg hl hr o ⟨v,ho.symm⟩ p hi hp hev
    t₀ (s.toNat + (t₀ a + t₀ b))
  refine ⟨x,?_,repair_edge hg o he _ hs⟩
  rw [h₀,h₁] at hbit
  exact (by decide : ∀ a b c d : 𝔽, ∀ s : Bool, a+b=(s.toNat:𝔽)+(c+d) →
    (decide (a+c=1) ^^ decide (b+d=1)) = s) _ _ _ _ _ hbit

/-- Fix the colors at the root and one comparison at an endpoint of an interior edge.
After root deletion, that same edge connects each color. -/
theorem one_repair_prescribed (hsize : 4 ≤ Fintype.card V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hr : intersectionCount g % 4 = 2)
    {e : E} (he : e ∉ star g none) {v : V} (hev : e ∈ star g (some v))
    {a b : E} (ha : a ∈ star g (some v)) (hb : b ∈ star g (some v)) (hne : a ≠ b)
    (s : Bool) {y : E → Bool} (hy : Even (∑ d ∈ star g none, (y d).toNat)) :
    ∃ z : E → Bool, Parity g z ∧ (∀ d ∈ star g none, z d = y d) ∧
      (z a ^^ z b) = s ∧ ∀ i, Away g none (color z i ∪ {e}) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨x₀,hx₀,hroot⟩⟩ := RootColors.nonempty_of_even v hg hy
  let t₀ (d : E) : 𝔽 := (x₀ d).toNat
  have ht : Flow g t₀ := by
    apply flow_stars.mpr
    intro i
    simpa only [t₀,Nat.cast_sum] using ZMod.eq_zero_iff_even.mpr (hx₀ i)
  obtain ⟨x,hbit,hs⟩ := one_repair_shift hsize hg hl hr he hev ha hb hne s t₀
  have hf : Flow g (x.val + t₀) := by
    intro f
    simp only [Pi.add_apply,add_mul,sum_add_distrib,x.property.1 f,ht f,add_zero]
  refine ⟨_,flow_parity hf,?_,hbit,hs⟩
  intro d hd
  rw [Pi.add_apply,x.property.2 d hd,zero_add]
  unfold t₀
  rw [hroot d hd]
  cases y d <;> rfl

#print axioms one_repair_shift
#print axioms one_repair_prescribed

end
end RailBridge.Paired
