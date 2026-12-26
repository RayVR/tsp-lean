import CornerBijection

/-!
# The four remaining matching indices

Two specified matchings alternate along the corner edges.
Each corner needs one more index. Each port has two corners
and a link that needs two indices. On a direct link the two
sets of indices agree. At a center they are complementary.
-/

namespace RailBridge.CubicSigns
open Finset Paired Binary
noncomputable section
local notation "𝔽" => ZMod 2

/-- The two ports either have the same pair or have disjoint pairs. -/
def rule (b : 𝔽) (X Y : Finset Tint) : Prop :=
  if b = 0 then X = Y else Disjoint X Y

def Allowed (b : 𝔽) (X Y : Finset Tint) : Prop :=
  X.card = 2 ∧ Y.card = 2 ∧ rule b X Y

theorem full_iff {X Y : Finset Tint} (hx : X.card = 2) (hy : Y.card = 2) :
    Disjoint X Y ↔ (X ∪ Y).card = 4 := by
  have h := card_union_add_card_inter X Y
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
  omega

theorem rule_compl {X Y : Finset Tint} (hx : X.card = 2) (hy : Y.card = 2) (b : 𝔽) :
    rule b Xᶜ Yᶜ ↔ rule b X Y := by
  have hc : Fintype.card Tint = 4 := by decide
  unfold rule
  split
  · simp
  rw [full_iff (by rw [card_compl,hx,hc]) (by rw [card_compl,hy,hc]),
    ← compl_inter,card_compl,hc,disjoint_iff_inter_eq_empty,← card_eq_zero]
  omega

/-- The two corners at this end of the edge. The second entry names
the edge opposite the corner in the triangle. -/
def near {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (g : E → V × V) (v : V) (e : E) : Finset (V × E) :=
  ((star g v).erase e).image (Prod.mk v)

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {g : E → V × V} {S : E → Bool → Finset (V × E)} {b : E → 𝔽}
    {d : V → E → Tint} {p : E → Bool → Finset Tint}

/-- A direct link keeps the two corners at each end together.
At a center all partitions into two pairs are permitted. -/
structure Split (g : E → V × V) (b : E → 𝔽) (S : E → Bool → Finset (V × E)) : Prop where
  size : ∀ e i, (S e i).card = 2
  total : ∀ e, S e false ∪ S e true = near g (g e).1 e ∪ near g (g e).2 e
  direct : ∀ e, b e = 0 → S e false = near g (g e).1 e ∧ S e true = near g (g e).2 e

/-- At each port, each of the four rows uses one incident edge. -/
def portRows (A : Finset (V × E)) (d : V → E → Tint) (P : Finset Tint) : Prop :=
  P.card = 2 ∧ ∀ c, (A.filter (fun i => d i.1 i.2 = c)).card + (if c ∈ P then 1 else 0) = 1

/-- The first table assigns one extra index to each corner.
The second assigns two indices to each link at each port.
The two entries for a direct link must agree. -/
def Completion (g : E → V × V) (b : E → 𝔽) (S : E → Bool → Finset (V × E))
    (d : V → E → Tint) (p : E → Bool → Finset Tint) : Prop :=
  (∀ v e, e ∉ star g v → d v e = 0) ∧
  (∀ e i, portRows (S e i) d (p e i)) ∧ ∀ e, rule (b e) (p e false) (p e true)

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem port_iff {A : Finset (V × E)} (ha : A.card = 2) (d : V → E → Tint) (P : Finset Tint) :
    portRows A d P ↔ (A.image (Function.uncurry d)).card = 2 ∧
      P = (A.image (Function.uncurry d))ᶜ := by
  let f := Function.uncurry d
  have hi : Set.InjOn f A ↔ (A.image f).card = 2 := by
    rw [← card_image_iff,ha]
  have hc : Fintype.card Tint = 4 := by decide
  constructor
  · rintro ⟨hp,h⟩
    have him : (A.image f).card = 2 := by
      apply hi.mp
      intro i h₁ j h₂ he
      have hl : (A.filter (fun a => d a.1 a.2 = f j)).card ≤ 1 := by
        have := h (f j)
        omega
      exact card_le_one.mp hl _ (mem_filter.mpr ⟨h₁,he⟩) _ (mem_filter.mpr ⟨h₂,rfl⟩)
    refine ⟨him,eq_of_subset_of_card_le ?_ (by rw [card_compl,hc,him,hp])⟩
    intro c hm
    refine mem_compl.mpr ?_
    intro he
    obtain ⟨i,hi,hic⟩ := mem_image.mp he
    have hz := h c
    simp [hm, filter_eq_empty_iff] at hz
    exact hz i.1 i.2 hi hic
  rintro ⟨h,rfl⟩
  refine ⟨by rw [card_compl,h,hc],?_⟩
  intro c
  have hu : ∑ a ∈ A, (if f a = c then 1 else 0 : ℕ) =
      ∑ x ∈ A.image f, (if x = c then 1 else 0 : ℕ) := by rw [sum_image (hi.mpr h)]
  change (A.filter (fun a => f a = c)).card + (if c ∈ (A.image f)ᶜ then 1 else 0) = 1
  rw [card_filter,hu]
  by_cases hm : c ∈ A.image f <;> simp [hm]

/-- Both links are forced by the colors of the incident corners. -/
theorem Split.completion_iff (h : Split g b S) (d : V → E → Tint) (p : E → Bool → Finset Tint) :
    Completion g b S d p ↔
    (∀ v e, e ∉ star g v → d v e = 0) ∧
    (∀ e, Allowed (b e) ((S e false).image (Function.uncurry d))
        ((S e true).image (Function.uncurry d))) ∧
    p = fun e i => ((S e i).image (Function.uncurry d))ᶜ := by
  simp only [Completion,port_iff (h.size _ _)]
  constructor
  · rintro ⟨hn,hp,he⟩
    refine ⟨hn,fun e => ⟨(hp e false).1,(hp e true).1,?_⟩,
      funext fun e => funext fun i => (hp e i).2⟩
    rw [← rule_compl (hp e false).1 (hp e true).1,← (hp e false).2,← (hp e true).2]
    exact he e
  rintro ⟨hn,he,rfl⟩
  refine ⟨hn,fun e i => ⟨?_,rfl⟩,?_⟩
  · cases i
    · exact (he e).1
    exact (he e).2.1
  exact fun e => (rule_compl (he e).1 (he e).2.1 _).mpr (he e).2.2

private theorem allowed_one {b : 𝔽} (hb : b ≠ 0)
    {X Y : Finset Tint} (hx : X.card ≤ 2) (hy : Y.card ≤ 2) :
    Allowed b X Y ↔ (X ∪ Y).card = 4 := by
  simp only [Allowed,rule,if_neg hb,disjoint_iff_inter_eq_empty,← card_eq_zero]
  have h := card_union_add_card_inter X Y
  omega

theorem near_card (hd : ∀ v, (star g v).card = 3) {v : V} {e : E} (he : e ∈ star g v) :
    (near g v e).card = 2 := by
  unfold near
  rw [card_image_of_injective _ (Prod.mk_right_injective v),card_erase_of_mem he,hd]

/-- At a center the partition of the four corners has no effect. -/
theorem Split.allowed_iff (h : Split g b S) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card = 3) (d : V → E → Tint) (e : E) :
    Allowed (b e) ((S e false).image (Function.uncurry d))
      ((S e true).image (Function.uncurry d)) ↔
    Allowed (b e) ((near g (g e).1 e).image (Function.uncurry d))
      ((near g (g e).2 e).image (Function.uncurry d)) := by
  by_cases he : b e = 0
  · rw [(h.direct e he).1,(h.direct e he).2]
  obtain ⟨hu,hv⟩ := Turns.end_stars hg e
  rw [allowed_one he (card_image_le.trans (h.size e false).le)
    (card_image_le.trans (h.size e true).le),
    allowed_one he (card_image_le.trans (near_card hd hu).le)
    (card_image_le.trans (near_card hd hv).le),← image_union,← image_union,h.total]

#print axioms Split.completion_iff
#print axioms Split.allowed_iff

end
end RailBridge.CubicSigns
