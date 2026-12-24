import BondPrices
import UniformRank.TwoMarkPrice
import IntersectionPrices
import LinkFee
import ForkRepair
import LevelPrices
import PriceAtoms

/-!
# States after a split at a neighbor of the root

Read each new edge as a pair of initial edges.
The four incident edges of each other vertex keep their colors.
Edge zero joins the removed vertex to the root.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

omit [Fintype E] in
theorem StarPrice.transport {D : Type} [DecidableEq D] {S : Finset E}
    {C : (E → Bool) → ℝ} (h : StarPrice S C) {f : E → D}
    (hi : Set.InjOn f ↑S) : StarPrice (S.image f) (fun x => C (x ∘ f)) := by
  obtain ⟨e,he,rfl,z,hz,hC⟩ := h
  refine ⟨f ∘ e,?_,image_image.symm,z,hz,fun x => hC _⟩
  intro i j hij
  exact he (hi (mem_image_of_mem e (mem_univ i)) (mem_image_of_mem e (mem_univ j)) hij)

def repArm (p : Fin 4 → E) : Smaller g v → E
  | .inl false => p 0
  | .inl true => p 2
  | .inr d => d.val

theorem Arms.rep (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2) (e)
    (he : e ∈ star g (a 0).val) : repArm p (collapse g v p e) = e := by
  rcases h.cases hl e with ⟨d,rfl⟩ | ⟨i,rfl⟩
  · rw [collapse_keep]
    rfl
  rw [h.simple ((h.incident i _).mp he),h.at_arm]
  rfl

theorem Arms.root_price (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {P : (Smaller g v → Bool) → ℝ} (hp : StarPrice (star (smooth g a) (a 0)) P) :
    StarPrice (star g (a 0).val) (fun y => P (y ∘ repArm p)) := by
  rw [← h.local_image hl] at hp
  have hh : StarPrice (((star g (a 0).val).image (collapse g v p)).image (repArm p))
      (fun y => P (y ∘ repArm p)) := by
    apply hp.transport
    intro i hi j hj hij
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    rw [h.rep hl d hd,h.rep hl e he] at hij
    rw [hij]
  rwa [image_image,image_congr (f := repArm p ∘ collapse g v p) (g := id) (fun e he => h.rep hl e he),image_id] at hh

theorem Arms.local_count (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (x : Smaller g v → Bool) (u : Rest v) :
    (∑ d ∈ star (smooth g a) u, (x d).toNat) =
    ∑ e ∈ star g u.val, (x (collapse g v p e)).toNat := by
  rw [← h.local_image hl,sum_image (h.local_inj hl u)]

theorem Arms.parity (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {x : Smaller g v → Bool} (hx : Parity (smooth g a) x) : Parity g (x ∘ collapse g v p) := by
  intro u
  by_cases hu : u = v
  · rw [hu,← h.image,sum_image h.distinct.injOn,Fin.sum_univ_four]
    simp only [Function.comp_apply,h.at_arm]
    exact ⟨(x (.inl false)).toNat + (x (.inl true)).toNat,
      by change (x (.inl false)).toNat + (x (.inl false)).toNat + (x (.inl true)).toNat +
        (x (.inl true)).toNat = _; omega⟩
  have he := hx ⟨u,hu⟩
  rw [h.local_count hl] at he
  exact he

theorem Arms.state (h : Arms g v p a) (x : Smaller g v → Bool) :
    cutState ((x ∘ collapse g v p) ∘ p) = if x (.inl false) = x (.inl true) then 0 else 1 := by
  simp [cutState,h.at_arm]

#print axioms Arms.parity

end
end RailBridge.Paired

/-!
# A price reply from a smaller graph

The price test gives a sufficient condition for vertex removal.
The smaller graph can have parallel edges and new four-edge cuts.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

variable [Fintype V]

private theorem rest_sum (v : V) (f : V → ℝ) :
    ∑ i, f i = ∑ j : Rest v, f j.val + f v := by
  rw [← sum_erase_add _ f (mem_univ v)]
  congr 1
  symm
  exact sum_bij (fun d _ => d.val) (fun d _ => mem_erase.mpr ⟨d.property,mem_univ _⟩)
    (fun _ _ _ _ he => Subtype.ext he)
    (fun i hi => ⟨⟨i,(mem_erase.mp hi).1⟩,mem_univ _,rfl⟩) (by intros; rfl)

/-- The reply extends to each root input after vertex removal. -/
theorem Arms.reply (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : RootedPrices (smooth g a) (a 0))
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {C : V → (E → Bool) → ℝ} (hC : ∀ u, StarPrice (star g u) (C u))
    (hu : C (a 0).val = (fun _ => 0))
    {z : Fin 4 → ℝ}
    (hz : ∀ x, Even (∑ e ∈ star g v, (x e).toNat) → C v x = z (cutState (x ∘ p)))
    (ha : Affordable (w ∘ p) z) : PriceReply g (a 0).val w C := by
  have ha' : max (z 1) (z 0 + 6 * min (w (p 1)) (min (w (p 2)) (w (p 3)))) ≤
      w (p 1) + min (w (p 2)) (w (p 3)) := ha
  let c : Rest v → (Smaller g v → Bool) → ℝ := fun u x => C u.val (x ∘ collapse g v p)
  have hc (u) : StarPrice (star (smooth g a) u) (c u) := by
    rw [← h.local_image hl]
    exact (hC u.val).transport (h.local_inj hl u)
  have hq' : ∀ e : Smaller g v, 0 ≤ splitCost w (max (w (p 2)) (w (p 3))) e := by
    rintro (b|d)
    · cases b
      · exact le_rfl
      · exact le_max_of_le_left (hw (p 2))
    · exact hw _
  obtain ⟨P,hP,hext⟩ := hs _ hq' c hc (by simp [c,hu])
  refine ⟨_,h.root_price hl hP,?_⟩
  intro y hy
  have he : Even (∑ d ∈ star (smooth g a) (a 0), ((y ∘ repArm p) d).toNat) := by
    rw [h.local_count hl]
    convert hy using 1
    apply sum_congr rfl
    intro d hd
    simp only [Function.comp_apply,h.rep hl d hd]
  obtain ⟨x,H,hx,hroot,hconn,hprice⟩ := hext _ he
  have hpar := h.parity hl hx
  obtain ⟨R,haway,hpay⟩ := h.repair_charge hl hconn w
  refine ⟨_,reopen p H R,hpar,?_,haway,?_⟩
  · intro d hd
    have hi : collapse g v p d ∈ star (smooth g a) (a 0) := by
      rw [← h.local_image hl]
      exact mem_image_of_mem _ hd
    exact (hroot _ hi).trans (congrArg y (h.rep hl d hd))
  · rw [rest_sum v,hz _ (hpar v),h.state]
    change 6 * (∑ d ∈ reopen p H R, w d) +
      ((∑ u, c u x) + z (if x (.inl false) = x (.inl true) then 0 else 1)) ≤
        (∑ d, w d) + P (y ∘ repArm p)
    have hpayment := h.payment hl w (max (w (p 2)) (w (p 3))) H R
    have h4 : ∑ i, w (p i) = w (p 0) + w (p 1) + w (p 2) + w (p 3) :=
      Fin.sum_univ_four fun i => w (p i)
    have hmm := min_add_max (w (p 2)) (w (p 3))
    have h1 := (le_max_left (z 1)
      (z 0 + 6 * min (w (p 1)) (min (w (p 2)) (w (p 3))))).trans ha'
    have h0 := (le_max_right (z 1)
      (z 0 + 6 * min (w (p 1)) (min (w (p 2)) (w (p 3))))).trans ha'
    have hw0 := hw (p 0)
    split_ifs at hpay hpayment ⊢ <;>
      linarith only [hprice,hpay,hpayment,h4,hmm,h1,h0,hw0]

#print axioms Arms.reply

end
end RailBridge.Paired

/-!
# The residual price test

It suffices to test graphs with a strict price excess for all splits at all root neighbors.
The conclusion applies at all smaller orders, also after a four-edge contraction.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

variable [Fintype V]

/-- Each root edge and partner give a strict price excess. -/
def NoSplit (g : E → V × V) (u : V) (w : E → ℝ) (C : V → (E → Bool) → ℝ) : Prop :=
  ∀ v, v ≠ u → ∀ p : Fin 4 → E, Function.Injective p → univ.image p = star g v →
    p 0 ∈ star g u → ∀ z, PriceBound z →
    (∀ x : E → Bool, Even (∑ d ∈ star g v, (x d).toNat) → C v x = z (cutState (x ∘ p))) →
    ¬ Affordable (w ∘ p) z

/-- A failure of the price test at the first possible order forces all local inequalities. -/
theorem no_split_of_failure {n : ℕ} (ih : AtomicPrices n)
    (h4 : 4 ≤ Fintype.card V) (hn : Fintype.card V ≤ n + 1)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    {u : V} {w : E → ℝ} (hw : ∀ d, 0 ≤ w d)
    {C : V → (E → Bool) → ℝ} (hC : ∀ v, StarPrice (star g v) (C v))
    (hu : C u = (fun _ => 0)) (h : ¬ PriceReply g u w C) : NoSplit g u w C := by
  intro v hv p hp he h0 z _ hz ha
  obtain ⟨a,harms⟩ := arms_of_simple (SixCuts.simple hg h6 h4) hp he
  have eq : (a 0).val = u :=
    congrArg Subtype.val ((harms.incident 0 ⟨u,Ne.symm hv⟩).mp h0)
  have hcard : Fintype.card (Rest v) = Fintype.card V - 1 := by simp [Rest]
  haveI : Nontrivial (Rest v) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hs := prices_of_atoms ih (by omega : Fintype.card (Rest v) ≤ n)
    (harms.quartic hl hg h6) (a 0)
  exact h (eq ▸ harms.reply hl hs hw hC (eq.symm ▸ hu) hz ha)

#print axioms no_split_of_failure

/-- Each split at a root neighbor has a strict price excess. The prices have sparse levels.
The sum for minimal cuts exceeds the repair budget. The strict tree bound exceeds the budget.
The trace bound must exceed the budget after every contraction,
even with the charges of two vertices set to zero. Each independent selection
of the specified comparisons must also give an excess.
If the count of cycle pairs is two modulo four, each interior edge requires
an excess after either endpoint price is removed. -/
def ResidualPrices (n : ℕ) : Prop :=
  ∀ {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
    (G : B → Option W × Option W), 4 ≤ Fintype.card (Option W) →
    Fintype.card (Option W) ≤ n → Quartic G → (∀ e, (G e).1 ≠ (G e).2) →
    SixCuts G → ∀ w : B → ℝ, (∀ e, 0 ≤ w e) →
    ∀ C : Option W → (B → Bool) → ℝ, (∀ v, StarPrice (star G v) (C v)) →
    C none = (fun _ => 0) → ∀ r : W, SparseLevels (interior G r) w →
    NoSplit G none w C → (∑ d, w d) < bondCost (interior G r) w →
    (intersectionCount G % 4 = 2 → ∀ e ∉ star G none, ∀ v : W,
      e ∈ star G (some v) → ∃ x, Parity G x ∧
        (∑ d, w d) < 6 * w e + ∑ i ∈ univ.erase (some v), C i x) →
    ∀ t, StarPriceSum G C t →
    (∑ d, w d) < (3 - 1/131072) * fee (interior G r) w ∅ + t / 4 →
    (∀ D : Finset W, D.card ≤ 2 → ∀ u,
      StarPriceSum G (fun v => if v ∈ D.image some then fun _ => 0 else C v) u →
      ∀ (S : Finset B) (k b : ℕ), b < k →
      (∀ f : W → W, (∀ e ∈ S, f (interior G r e).1 = f (interior G r e).2) →
        k * ((univ.image f).card - 1) ≤
          b * (univ.filter fun e => f (interior G r e).1 ≠ f (interior G r e).2).card) →
      (∑ d, w d) < 6 * (∑ d ∈ S, w d) + 6 * ((b : ℝ)/k) * fee (interior G r) w S + u / 4) →
    (∃ A L : W → B, (∀ v, A v ∈ star G (some v) ∧ L v ∈ star G (some v) ∧ A v ≠ L v) ∧
      ∀ D, FreePairs G D A L → ∀ M : W → ℝ, (∀ v ∉ D, 0 ≤ M v ∧ ∀ x, C (some v) x ≤ M v) →
      ∀ (S : Finset B) (k b : ℕ), b < k →
      (∀ f : W → W, (∀ e ∈ S, f (interior G r e).1 = f (interior G r e).2) →
        k * ((univ.image f).card - 1) ≤
          b * (univ.filter fun e => f (interior G r e).1 ≠ f (interior G r e).2).card) →
      (∑ d, w d) < 6 * (∑ d ∈ S, w d) +
        6 * (1/9 + 8/9*((b : ℝ)/k)) * fee (interior G r) w S + (∑ v ∈ Dᶜ, M v) / 3) →
    PriceReply G none w C

theorem atomic_prices_of_residual {n : ℕ} (h : ResidualPrices n) : AtomicPrices n := by
  induction n with
  | zero =>
    intro W B _ _ _ _ G h4 hn
    omega
  | succ n ih =>
    have ih' : AtomicPrices n := ih (fun G h4 hn => h G h4 (Nat.le_succ_of_le hn))
    intro W B _ _ _ _ G h4 hn hg hl h6 w hw C hC
    let D : Option W → (B → Bool) → ℝ := Option.elim' (fun _ => 0) C
    have hD (v) : StarPrice (star G v) (D v) := by
      cases v with
      | none => exact StarPrice.zero (hg.degree none)
      | some v => exact hC v
    have hr : PriceReply G none w D := by
      apply Classical.byContradiction
      intro hf
      obtain ⟨r⟩ : Nonempty W := Fintype.card_pos_iff.mp (by
        rw [Fintype.card_option] at h4
        omega)
      obtain ⟨q,hq,hs,hf'⟩ := sparse_failure r hw hf
      have ns := no_split_of_failure ih' h4 hn hg hl h6 hq hD rfl hf'
      have he := lt_of_not_ge fun hcost => hf' (bond_reply h4 hg hl h6 hq hD rfl r hcost)
      obtain ⟨t,ht⟩ := star_price_sum_exists hD
      have he' := lt_of_not_ge fun hcost => hf' (strict_tree_reply h4 hg h6 hq hD rfl r ht hcost)
      refine hf' (h G h4 hn hg hl h6 q hq D hD rfl r hs ns he ?_ t ht he' ?_ ?_)
      · intro hcount e he v hv
        obtain ⟨p,hp,hp'⟩ := number_star _ (hg.degree none)
        obtain ⟨a,ha⟩ := arms_of_simple (h6.simple hg h4) hp hp'
        have hsize : 4 ≤ Fintype.card W := by
          simpa [Rest,Fintype.card_option] using Fintype.card_le_of_injective a ha.simple
        by_contra! hbad
        exact hf' (intersection_reply hsize hg hl hcount he hv (hD _) hbad)
      · intro Y hY u hu S k b hk hd
        exact lt_of_not_ge fun hcost =>
          hf' (two_mark_reply h4 hg h6 hq hD rfl r hY hk hd hu hcost)
      obtain ⟨A,L,hpair,hpaid⟩ := signed_reply h4 hg h6 hq hD rfl r
      refine ⟨A,L,hpair,?_⟩
      intro U hu M hM S k b hk hd
      exact lt_of_not_ge fun hcost => hf' (hpaid U hu M hM S k b hk hd hcost)
    obtain ⟨P,hP,hext⟩ := hr
    refine ⟨P,hP,?_⟩
    intro y hy
    obtain ⟨x,H,hx,hy',hh,hcost⟩ := hext y hy
    refine ⟨x,H,hx,hy',fun r b => (hh b).interior r,?_⟩
    simpa [Fintype.sum_option,D] using hcost

#print axioms atomic_prices_of_residual
end
end RailBridge.Paired

/-!
# Mean price gain at a split vertex

Use a distribution of feasible rows on the smaller graph. Suppose the two smaller edges at the split vertex have different colors with rate `2 / 3`.

Each row gets the repair arms of `Arms.repair_charge`. The mean of the lifted cost is at
most the mean of the smaller cost, less `w (p 0)` and less the threshold
`w (p 1) + min (w (p 2)) (w (p 3)) - 2 * min (w (p 1)) (min (w (p 2)) (w (p 3)))`.
-/

namespace RailBridge.Paired
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- The mean price gain of the lifted rows.

`μ` is the law on the rows `x i` with repair sets `H i` of the smaller graph. `hsep` is the
only separation condition on the law. The result gives repair arms `R i` for each row. The lifted rows
keep parity and connection, and the mean lifted cost with the state price at `v` obeys the
given bound. -/
theorem Arms.mean_gain (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (w : E → ℝ) {z : Fin 4 → ℝ} (hz : z 0 + 2 * z 1 ≤ 0)
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    {x : Ω → Smaller g v → Bool} {H : Ω → Finset (Smaller g v)}
    (hx : ∀ i, Parity (smooth g a) (x i))
    (hc : ∀ i b, Away (smooth g a) (a 0) (color (x i) b ∪ H i))
    (hsep : sep μ x (.inl false) (.inl true) = 2 / 3) :
    ∃ R : Ω → Finset (Fin 4),
      (∀ i, Parity g (x i ∘ collapse g v p)) ∧
      (∀ i b, Away g (a 0).val
        (color (x i ∘ collapse g v p) b ∪ reopen p (H i) (R i))) ∧
      ∑ i, μ i * (6 * (∑ e ∈ reopen p (H i) (R i), w e) - ∑ e, w e +
          z (cutState ((x i ∘ collapse g v p) ∘ p))) ≤
        ∑ i, μ i * (6 * (∑ e ∈ H i, splitCost w (max (w (p 2)) (w (p 3))) e) -
          ∑ e : Smaller g v, splitCost w (max (w (p 2)) (w (p 3))) e) -
        w (p 0) -
        (w (p 1) + min (w (p 2)) (w (p 3)) -
          2 * min (w (p 1)) (min (w (p 2)) (w (p 3)))) := by
  choose R hR hpay using fun i => h.repair_charge hl (hc i) w
  refine ⟨R,fun i => h.parity hl (hx i),hR,?_⟩
  -- The bound for one row.
  have hrow : ∀ i, 6 * (∑ e ∈ reopen p (H i) (R i), w e) - ∑ e, w e +
      z (cutState ((x i ∘ collapse g v p) ∘ p)) ≤
      6 * (∑ e ∈ H i, splitCost w (max (w (p 2)) (w (p 3))) e) -
          ∑ e : Smaller g v, splitCost w (max (w (p 2)) (w (p 3))) e -
        (w (p 0) + w (p 1) + min (w (p 2)) (w (p 3))) +
        (z 0 + 6 * min (w (p 1)) (min (w (p 2)) (w (p 3))) +
          diff (x i (.inl false)) (x i (.inl true)) *
            (z 1 - (z 0 + 6 * min (w (p 1)) (min (w (p 2)) (w (p 3)))))) := by
    intro i
    rw [h.state]
    simp only [diff]
    have hpayment := h.payment hl w (max (w (p 2)) (w (p 3))) (H i) (R i)
    have h4 : ∑ i, w (p i) = w (p 0) + w (p 1) + w (p 2) + w (p 3) :=
      Fin.sum_univ_four fun i => w (p i)
    have hmm := min_add_max (w (p 2)) (w (p 3))
    have hp := hpay i
    split_ifs at hp hpayment ⊢ <;> linarith only [hp,hpayment,h4,hmm]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hrow i) (hμ i)
  -- The mean of a row bound that is affine in the difference of the two colors.
  have split : ∀ (A D : Ω → ℝ) (c u t : ℝ),
      ∑ i, μ i * (A i - c + (u + D i * (t - u))) =
        ∑ i, μ i * A i - c * ∑ i, μ i + (u * ∑ i, μ i + (t - u) * ∑ i, μ i * D i) := by
    intro A D c u t
    have e : ∀ i, μ i * (A i - c + (u + D i * (t - u))) =
        μ i * A i - c * μ i + (u * μ i + (t - u) * (μ i * D i)) := fun i => by ring
    refine (sum_congr rfl fun i _ => e i).trans ?_
    rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have hs : ∑ i, μ i * diff (x i (.inl false)) (x i (.inl true)) = 2 / 3 := hsep
  have key := split
    (fun i => 6 * (∑ e ∈ H i, splitCost w (max (w (p 2)) (w (p 3))) e) -
      ∑ e : Smaller g v, splitCost w (max (w (p 2)) (w (p 3))) e)
    (fun i => diff (x i (.inl false)) (x i (.inl true)))
    (w (p 0) + w (p 1) + min (w (p 2)) (w (p 3)))
    (z 0 + 6 * min (w (p 1)) (min (w (p 2)) (w (p 3)))) (z 1)
  simp only [hμ1,hs] at key
  linarith only [hsum,key,hz]

#print axioms Arms.mean_gain

end RailBridge.Paired

/-!
# The inequality for two stars

Four bits `r₁ r₂ r₃ r₄` have even sum, and the four bits `r₃ e f t` have even sum.
Then the seven comparisons `(e, r₁)`, `(e, r₂)`, `(f, r₁)`, `(f, r₂)`, `(t, r₃)`,
`(t, r₄)` and `(r₁, r₂)` have a maximum sum of 4. Thus if each of the first six
separations is at least 2/3, the bits `r₁` and `r₂` agree with weight 1.
-/

namespace RailBridge.Paired

private theorem two_star_parity (a b c d : Bool)
    (h : Even (a.toNat + b.toNat + c.toNat + d.toNat)) : a = b ↔ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact absurd h (by decide) | simp

private theorem two_star_split (e a b : Bool) (h : a ≠ b) : diff e a + diff e b = 1 := by
  cases e <;> cases a <;> cases b <;>
    first | exact absurd rfl h | norm_num [diff]

private theorem two_star_same (a c e f t : Bool)
    (h : Even (c.toNat + e.toNat + f.toNat + t.toNat)) :
    diff e a + diff f a + diff t c ≤ 2 := by
  cases a <;> cases c <;> cases e <;> cases f <;> cases t <;>
    first | exact absurd h (by decide) | norm_num [diff]

/-- The seven bits at two stars satisfy one inequality. -/
theorem two_star_point (a b c d e f t : Bool)
    (hr : Even (a.toNat + b.toNat + c.toNat + d.toNat))
    (hv : Even (c.toNat + e.toNat + f.toNat + t.toNat)) :
    diff e a + diff e b + diff f a + diff f b + diff t c + diff t d + diff a b ≤ 4 := by
  by_cases hab : a = b
  · have hcd : c = d := (two_star_parity a b c d hr).mp hab
    subst hab hcd
    rw [show diff a a = 0 by simp [diff]]
    linear_combination 2 * two_star_same a c e f t hv
  · have hcd : c ≠ d := fun h => hab ((two_star_parity a b c d hr).mpr h)
    rw [show diff a b = 1 by simp [diff, hab]]
    linear_combination two_star_split e a b hab + two_star_split f a b hab +
      two_star_split t c d hcd

/-- Mean separation at two stars. -/
theorem two_star_sep {E Ω : Type} [Fintype E] [Fintype Ω] (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (x : Ω → E → Bool) (r₁ r₂ r₃ r₄ e f t : E)
    (hr : ∀ i, Even ((x i r₁).toNat + (x i r₂).toNat + (x i r₃).toNat + (x i r₄).toNat))
    (hv : ∀ i, Even ((x i r₃).toNat + (x i e).toNat + (x i f).toNat + (x i t).toNat)) :
    sep p x e r₁ + sep p x e r₂ + sep p x f r₁ + sep p x f r₂ + sep p x t r₃ +
      sep p x t r₄ + sep p x r₁ r₂ ≤ 4 := by
  have key : ∀ i, p i * diff (x i e) (x i r₁) + p i * diff (x i e) (x i r₂) +
      p i * diff (x i f) (x i r₁) + p i * diff (x i f) (x i r₂) +
      p i * diff (x i t) (x i r₃) + p i * diff (x i t) (x i r₄) +
      p i * diff (x i r₁) (x i r₂) ≤ 4 * p i := by
    intro i
    have h := mul_le_mul_of_nonneg_left (two_star_point _ _ _ _ _ _ _ (hr i) (hv i)) (hp i)
    linarith
  have total : sep p x e r₁ + sep p x e r₂ + sep p x f r₁ + sep p x f r₂ + sep p x t r₃ +
      sep p x t r₄ + sep p x r₁ r₂ =
      ∑ i, (p i * diff (x i e) (x i r₁) + p i * diff (x i e) (x i r₂) +
        p i * diff (x i f) (x i r₁) + p i * diff (x i f) (x i r₂) +
        p i * diff (x i t) (x i r₃) + p i * diff (x i t) (x i r₄) +
        p i * diff (x i r₁) (x i r₂)) := by
    simp only [sep, rate, Finset.sum_add_distrib]
  rw [total]
  refine (Finset.sum_le_sum fun i _ => key i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, hs, mul_one]

/-- If each of the first six separations is at least 2/3, the last separation is zero. -/
theorem two_star_sep_eq_zero {E Ω : Type} [Fintype E] [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (x : Ω → E → Bool) (r₁ r₂ r₃ r₄ e f t : E)
    (hr : ∀ i, Even ((x i r₁).toNat + (x i r₂).toNat + (x i r₃).toNat + (x i r₄).toNat))
    (hv : ∀ i, Even ((x i r₃).toNat + (x i e).toNat + (x i f).toNat + (x i t).toNat))
    (h1 : 2 / 3 ≤ sep p x e r₁) (h2 : 2 / 3 ≤ sep p x e r₂) (h3 : 2 / 3 ≤ sep p x f r₁)
    (h4 : 2 / 3 ≤ sep p x f r₂) (h5 : 2 / 3 ≤ sep p x t r₃) (h6 : 2 / 3 ≤ sep p x t r₄) :
    sep p x r₁ r₂ = 0 := by
  have h0 : 0 ≤ sep p x r₁ r₂ := by
    simp only [sep, rate]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (by unfold diff; split_ifs <;> norm_num)
  linarith [two_star_sep p hp hs x r₁ r₂ r₃ r₄ e f t hr hv]

end RailBridge.Paired

#print axioms RailBridge.Paired.two_star_sep_eq_zero
