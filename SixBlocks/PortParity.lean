import SixBlocks.BoundaryHall
import SixBlocks.TwoFactor

/-!
# A choice of the exceptional city with no bipartition

An even color prescription at six ports can prevent degree two at every city.
In this case one edge has a conflict. Choose the exception away from its ends.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V} {x : E → Bool} {z : V → Bool} {e : E}

/-- The two degrees are even. Only one specified row at one city
can have degree below two. -/
def Fits (g : E → V × V) (S : Finset V) (y : E → Bool) (u : V) (c : Bool) : Prop :=
  ∀ v ∈ S, ∀ b, Even (star g v ∩ color y b).card ∧
    ((star g v ∩ color y b).card < 2 → v = u ∧ b = c)

/-- Give the edge in conflict its less preferred color at each end.
Every other edge supplies a unit of preferred degree at its assigned city. -/
theorem color_away (hs : SixShore g S) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : (border g S).card = 6)
    (hz : (conflicts g S x z).card = 1) {u : V} (hu : u ∈ S)
    (he : Disjoint (star g u) (conflicts g S x z)) :
    ∃ y : E → Bool, (∀ i ∈ border g S, y i = x i) ∧
      ∀ v ∈ S, (star g v ∩ color y (z v)).card = 2 + if u = v then 2 else 0 := by
  let R := conflicts g S x z
  let P := contacts g S \ R
  obtain ⟨t,ht,hd⟩ := hs.assign hg hb (conflicts_subset hl) hz hu he
  let y (a : E) := if a ∈ border g S then x a
    else if a ∈ R then !z (g a).1 else z (t a)
  refine ⟨y,fun i hi => if_pos hi,fun v hv => ?_⟩
  have hstar (a : E) (ha : a ∈ star g v) :
      y a = z v ↔ a ∈ P ∧ t a = v := by
    have hm : a ∈ contacts g S := mem_biUnion.mpr ⟨v,hv,ha⟩
    by_cases h : a ∈ border g S
    · have h₁ : ∀ w ∈ S, a ∈ star g w → pin g S a = w := by
        intro w hw hw'
        exact mem_singleton.mp ((pin_contact h (singleton_subset_iff.mpr hw)).mp
          (mem_biUnion.mpr ⟨w,mem_singleton_self _,hw'⟩))
      have h₂ : a ∈ P ↔ x a = z v := by
        rw [show P = contacts g S \ R from rfl,mem_sdiff,and_iff_right hm]
        simp only [R,link_conflict h,h₁ v hv ha,ne_eq,not_not]
      rw [show y a = x a from if_pos h,← h₂]
      exact ⟨fun hp => ⟨hp,(h₁ _ (ht a hp).1 (ht a hp).2).symm.trans (h₁ v hv ha)⟩,And.left⟩
    have hi : a ∈ inside g S := by
      have : (g a).1 ∈ S ↔ (g a).2 ∈ S := by simpa [mem_border] using h
      have := (mem_contacts.mp hm).2
      exact mem_inside.mpr (by tauto)
    by_cases hr : a ∈ R
    · have ha' : z (g a).1 = z v := by
        rcases (star_ends.mp ha).2 with h₁|h₁
        · rw [h₁]
        exact ((internal_conflict hi).mp hr).trans (congrArg z h₁)
      simp only [y,if_neg h,if_pos hr,ha',P,mem_sdiff,hr,not_true_eq_false,and_false,
        false_and,if_true,iff_false,Bool.not_eq_self]
    have hp : a ∈ P := mem_sdiff.mpr ⟨hm,hr⟩
    have hne : z (g a).1 ≠ z (g a).2 := fun heq => hr ((internal_conflict hi).mpr heq)
    simp only [y,if_neg h,if_neg hr,hp,true_and]
    refine ⟨fun h' => ?_,fun h' => congrArg z h'⟩
    rcases (star_ends.mp (ht a hp).2).2 with h₁|h₁ <;>
      rcases (star_ends.mp ha).2 with h₂|h₂ <;>
      first | exact h₁.symm.trans h₂ | exact (hne (by rw [h₁,h₂];exact h')).elim |
        exact (hne (by rw [h₂,h₁];exact h'.symm)).elim
  have heq : star g v ∩ color y (z v) = P.filter fun a => t a = v := by
    ext a
    simp only [mem_inter,color,mem_filter,mem_univ,true_and]
    refine ⟨fun h => (hstar a h.1).mp h.2,fun h => ?_⟩
    have ha := (ht a h.1).2
    rw [h.2] at ha
    exact ⟨ha,(hstar a ha).mpr h⟩
  rw [heq]
  exact hd v hv

/-- All but at most two cities can serve as the only possible exception. -/
theorem SixShore.choices (hs : SixShore g S) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : (border g S).card = 6)
    (hx : Even (∑ e ∈ border g S, (x e).toNat)) :
    ∃ U ⊆ S, S.card ≤ U.card + 2 ∧ ∀ u ∈ U, ∃ (y : E → Bool) (c : Bool),
      (∀ a ∈ border g S, y a = x a) ∧ Fits g S y u c := by
  rcases factor_or_conflict hg hl hs hb hx with ⟨y,hy,hd⟩|⟨z,hz⟩
  · refine ⟨S,Subset.rfl,by omega,fun u _ => ⟨y,true,hy,fun v hv b => ?_⟩⟩
    rw [unforced_degree hg (hd v hv)]
    exact ⟨even_two,by omega⟩
  obtain ⟨a,ha⟩ := card_eq_one.mp hz
  let D := ({(g a).1,(g a).2} : Finset V)
  refine ⟨S \ D,sdiff_subset,?_,?_⟩
  · have hc := card_sdiff_add_card_inter S D
    have := card_le_card (show S ∩ D ⊆ D from inter_subset_right)
    have hd : D.card = 2 := by simp [D,hl a]
    omega
  intro u hu
  obtain ⟨hu,he⟩ := mem_sdiff.mp hu
  have hn : Disjoint (star g u) (conflicts g S x z) := by
    rw [ha,disjoint_singleton_right]
    intro h
    exact he (by simpa [D,eq_comm] using (star_ends.mp h).2)
  obtain ⟨y,hy,hd⟩ := color_away hs hg hl hb hz hu hn
  refine ⟨y,!z u,hy,fun v hv b => ?_⟩
  have hh := hd v hv
  have ha' := complement_degree hg y v (z v)
  by_cases hb' : b = z v
  · subst b
    rw [hh]
    split <;> exact ⟨by decide,by omega⟩
  rw [Bool.eq_not_of_ne hb']
  split at hh
  · next hv =>
      rw [show (star g v ∩ color y (!z v)).card = 0 by omega]
      exact ⟨Even.zero,fun _ => by simp [hv]⟩
  rw [show (star g v ∩ color y (!z v)).card = 2 by omega]
  exact ⟨even_two,by omega⟩

/-- The three prescriptions can coincide. Use different exceptional cities. -/
theorem SixShore.extend_three (hs : SixShore g S) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : (border g S).card = 6) (hn : 5 ≤ S.card)
    (x : Fin 3 → E → Bool) (hx : ∀ j, Even (∑ e ∈ border g S, (x j e).toNat)) :
    ∃ (y : Fin 3 → E → Bool) (u : Fin 3 → V) (c : Fin 3 → Bool),
      (∀ j e, e ∈ border g S → y j e = x j e) ∧ Function.Injective u ∧
      ∀ j, u j ∈ S ∧ Fits g S (y j) (u j) (c j) := by
  choose U hu hc he using fun i => hs.choices hg hl hb (hx i)
  have hall (A : Finset (Fin 3)) : A.card ≤ (A.biUnion U).card := by
    rcases A.eq_empty_or_nonempty with h|⟨j,hj⟩
    · simp [h]
    have := (card_le_univ A).trans_eq (Fintype.card_fin 3)
    have := hc j
    have := card_le_card (subset_biUnion_of_mem U hj)
    omega
  obtain ⟨u,hi,ha⟩ := (all_card_le_biUnion_card_iff_exists_injective U).mp hall
  choose y c hy hf using fun j => he j (u j) (ha j)
  exact ⟨y,u,c,hy,hi,fun j => ⟨hu j (ha j),hf j⟩⟩

#print axioms color_away
#print axioms SixShore.choices
#print axioms SixShore.extend_three

/-- A single conflict gives the exact set of possible exceptional cities.
None of its ends in the shore can be that city. -/
theorem exception_iff (hs : SixShore g S) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : (border g S).card = 6)
    (hz : (conflicts g S x z).card = 1) {u : V} (hu : u ∈ S) :
    (∃ y : E → Bool, (∀ e ∈ border g S, y e = x e) ∧
      ∀ v ∈ S, v ≠ u → (star g v ∩ color y true).card = 2) ↔
    Disjoint (star g u) (conflicts g S x z) := by
  constructor
  · rintro ⟨y,hy,hd⟩
    have hc := preferred_count hg hb hy z
    let R := conflicts g S x z
    let T v := (star g v ∩ color y (z v)) \ R
    have hv (v) (hv : v ∈ S.erase u) : (T v).card ≤ 2 :=
      (card_le_card sdiff_subset).trans_eq
        (unforced_degree hg (hd v (mem_erase.mp hv).2 (mem_erase.mp hv).1) _)
    have hsum := sum_le_sum hv
    rw [sum_const,smul_eq_mul,card_erase_of_mem hu] at hsum
    have heq := sum_erase_add S (fun v => (T v).card) hu
    dsimp only at heq
    have ht : T u ⊆ star g u \ R := sdiff_subset_sdiff inter_subset_left (Subset.refl _)
    have hh := card_le_card ht
    have hp := card_sdiff_add_card_inter (star g u) R
    have := hg.degree u
    have := card_pos.mpr (show S.Nonempty from ⟨u,hu⟩)
    change 2 * S.card + 3 ≤ (conflicts g S x z).card + ∑ v ∈ S, (T v).card at hc
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp
      (show (star g u ∩ R).card = 0 by omega))
  intro he
  obtain ⟨y,hy,hd⟩ := color_away hs hg hl hb hz hu he
  refine ⟨y,hy,fun v hv hne => ?_⟩
  have h := hd v hv
  rw [if_neg (Ne.symm hne),add_zero] at h
  have hc := complement_degree hg y v (z v)
  cases h₁ : z v <;> simp [h₁] at h hc <;> omega

#print axioms exception_iff

end
end RailBridge.SixBlock
