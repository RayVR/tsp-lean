import CornerSlots

/-!
# Count completions of two prescribed matchings

The two fixed rows alternate at the ports and agree at the centers.
The remaining four rows are ordered. Each port records its two
incident corner edges. Their order and the splits at centers do
not affect the count.
-/

namespace RailBridge.CubicSigns
open Finset Paired Binary
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {g : E → V × V} {S : E → Bool → Finset (V × E)} {b : E → 𝔽}
    {d : V → E → Tint} {p : E → Bool → Finset Tint}

private theorem near_image (g : E → V × V) (d : V → E → Tint) (v : V) (e : E) :
    (near g v e).image (Function.uncurry d) = ((star g v).erase e).image (d v) := by
  rw [near,image_image]
  rfl

private theorem corner_colors
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hd : ∀ v, (star g v).card = 3)
    (h : ∀ e, Allowed (b e) ((near g (g e).1 e).image (Function.uncurry d))
      ((near g (g e).2 e).image (Function.uncurry d))) :
    ∀ v, Set.InjOn (d v) (star g v) := by
  intro v i hi j hj he
  change i ∈ star g v at hi
  change j ∈ star g v at hj
  have hcard : 1 < ((star g v).erase i).card := by rw [card_erase_of_mem hi,hd]; decide
  obtain ⟨e,he',hej⟩ := exists_mem_ne hcard j
  obtain ⟨hei,hv⟩ := mem_erase.mp he'
  have hk : ((near g v e).image (Function.uncurry d)).card = 2 := by
    rcases (CycleMidpoint.star_iff hg).mp hv with rfl|rfl
    · exact (h e).1
    exact (h e).2.1
  rw [near_image] at hk
  have hi' : Set.InjOn (d v) ((star g v).erase e) :=
    card_image_iff.mp (by rw [hk,card_erase_of_mem hv, hd v])
  exact hi' (mem_erase.mpr ⟨hei.symm,hi⟩) (mem_erase.mpr ⟨hej.symm,hj⟩) he

private theorem near_pair
    (hd : ∀ v, (star g v).card = 3) (hi : ∀ v, Set.InjOn (d v) (star g v))
    {v : V} {e : E} (he : e ∈ star g v) :
    (near g v e).image (Function.uncurry d) = ({missing g d v,d v e} : Finset Tint)ᶜ := by
  rw [near_image]
  apply eq_of_subset_of_card_le
  · intro c hc
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hc
    obtain ⟨hne,hm⟩ := mem_erase.mp hi'
    have h₁ := (unused hi hd _ hm).symm
    have h₂ : d v i ≠ d v e := fun h => hne (hi _ hm he h)
    simp [h₁,h₂]
  rw [card_image_of_injOn ((hi v).mono (erase_subset e (star g v))),
    card_erase_of_mem he,hd, card_compl]
  simp [unused hi hd _ he,Binary.Tint,ZMod.card]

private theorem endpoints_iff
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hd : ∀ v, (star g v).card = 3)
    (hi : ∀ v, Set.InjOn (d v) (star g v)) (e : E) (a : 𝔽) :
    Allowed a ((near g (g e).1 e).image (Function.uncurry d))
      ((near g (g e).2 e).image (Function.uncurry d)) ↔
    Fits a (missing g d (g e).1) (d (g e).1 e)
      (missing g d (g e).2) (d (g e).2 e) := by
  obtain ⟨hu,hv⟩ := Turns.end_stars hg e
  have h₁ : ({missing g d (g e).1, d (g e).1 e} : Finset Tint).card = 2 :=
    by simp [unused hi hd _ hu]
  have h₂ : ({missing g d (g e).2, d (g e).2 e} : Finset Tint).card = 2 :=
    by simp [unused hi hd _ hv]
  rw [near_pair hd hi hu,near_pair hd hi hv,Allowed,rule_compl h₁ h₂]
  rw [card_compl,card_compl,h₁,h₂,show Fintype.card Tint = 4 by decide]
  exact (and_iff_right rfl).trans (and_iff_right rfl)

theorem Split.rows_iff (h : Split g b S) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card = 3) (d : V → E → Tint) (p : E → Bool → Finset Tint) :
    Completion g b S d p ↔ Signed g b d ∧
      p = fun e i => ((S e i).image (Function.uncurry d))ᶜ := by
  rw [h.completion_iff]
  simp_rw [h.allowed_iff hg hd]
  constructor
  · rintro ⟨hn,he,hp⟩
    have hi := corner_colors hg hd he
    exact ⟨⟨hn,hi,fun e => (endpoints_iff hg hd hi _ _).mp (he e)⟩,hp⟩
  rintro ⟨⟨hn,hi,he⟩,hp⟩
  exact ⟨hn,fun e => (endpoints_iff hg hd hi _ _).mpr (he e),hp⟩

/-- The two tables record the indices on the corners and the links.
All four remaining matchings are labeled. -/
theorem completion_count [Fintype V] [Nonempty E]
    (hg : ∀ e, (g e).1 ≠ (g e).2) (hc : Connected g univ)
    (hd : ∀ v, (star g v).card = 3) (hb : ∑ e, b e = 0) (h : Split g b S) :
    Nat.card {z : (V → E → Tint) × (E → Bool → Finset Tint) // Completion g b S z.1 z.2} =
      Nat.card {f // Tait g f} * 2 ^ (Fintype.card V / 2 + 1) := by
  rw [← corner_count hg hc hd hb]
  refine Nat.card_congr
    { toFun := fun z => ⟨z.val.1, ((h.rows_iff hg hd _ _).mp z.property).1⟩
      invFun := fun d => ⟨(d.val,fun e i => ((S e i).image (Function.uncurry d.val))ᶜ),
        (h.rows_iff hg hd _ _).mpr ⟨d.property,rfl⟩⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl (((h.rows_iff hg hd _ _).mp z.property).2.symm))
      right_inv := fun _ => rfl }

#print axioms Split.rows_iff
#print axioms completion_count
end
end RailBridge.CubicSigns
