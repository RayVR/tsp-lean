import SixBlocks.Chips
import Mathlib.Data.ZMod.Basic

/-!
# The colors from the matched seats

At a selected city, all local chips can pair. This permits any even red degree.
At the other cities each red tip must occupy one of the two seats.
-/

namespace RailBridge.SixBlock
open Finset Paired PairRank
open Uniform hiding tip
noncomputable section

open Chip

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S U : Finset V} {x : E → Bool} {v : V} {e : E}

def site : Chip V E → V
  | seat w _ => w
  | tip w _ => w

def flexible (U : Finset V) (t z : Chip V E) : Prop :=
  adjacent t z ∨ site t ∈ U ∧ site t = site z ∧ t ≠ z

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem flexible_symm ⦃t z : Chip V E⦄ (h : flexible U t z) : flexible U z t := by
  rcases h with h|⟨hm,he,hn⟩
  · exact Or.inl (adjacent_symm h)
  exact Or.inr ⟨he ▸ hm,he.symm,Ne.symm hn⟩

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem flexible_ne ⦃t z : Chip V E⦄ (h : flexible U t z) : t ≠ z := by
  rintro rfl
  cases t <;> simp [flexible,adjacent] at h

/-- An edge is red at a city if its tip has a local partner. -/
private theorem local_color {f : Chip V E → Chip V E}
    (hf : ∀ t ∈ board g S x, f t ∈ board g S x ∧ f (f t) = t ∧ flexible U t (f t))
    (hv : v ∈ S) (he : e ∈ star g v) :
    (if e ∈ border g S then x e else decide (f (tip (g e).1 e) ≠ tip (g e).2 e)) = true ↔
      tip v e ∈ board g S x ∧ site (f (tip v e)) = v := by
  have he' := star_ends.mp he
  have hfar (ht : tip v e ∈ board g S x) (hn : site (f (tip v e)) ≠ v) :
      e ∈ inside g S ∧ f (tip (g e).1 e) = tip (g e).2 e := by
    obtain ⟨hc,hi,ha⟩ := hf _ ht
    have had := ha.resolve_right fun h => hn h.2.1.symm
    cases h : f (tip v e) with
    | seat w i =>
      rw [h] at hn had
      exact (hn (Eq.symm (show v = w from had))).elim
    | tip w j =>
      rw [h] at hc hi had
      obtain ⟨hn',rfl⟩ := show v ≠ w ∧ e = j from had
      have hw := (tip_mem.mp hc).1
      have hew := (star_ends.mp (tip_mem.mp hc).2.1).2
      rcases he'.2 with h₁|h₁ <;> rcases hew with h₂|h₂
      · exact (hn' (h₁.symm.trans h₂)).elim
      · rw [mem_inside,h₁,h₂]
        exact ⟨⟨hv,hw⟩,h⟩
      · rw [mem_inside,h₁,h₂]
        exact ⟨⟨hw,hv⟩,hi⟩
      exact (hn' (h₁.symm.trans h₂)).elim
  by_cases hb : e ∈ border g S
  · have hi : e ∉ inside g S := fun h =>
      mem_border.mp hb (iff_of_true (mem_inside.mp h).1 (mem_inside.mp h).2)
    rw [if_pos hb]
    refine ⟨fun h => ?_,fun h => (tip_mem.mp h.1).2.2.resolve_left hi⟩
    have ht := tip_mem.mpr ⟨hv,he,Or.inr h⟩
    exact ⟨ht,Classical.byContradiction fun hn => hi (hfar ht hn).1⟩
  have hi : e ∈ inside g S := by
    have : e ∈ contacts g S := mem_biUnion.mpr ⟨v,hv,he⟩
    have := (mem_contacts.mp this).2
    simp only [mem_border,not_not] at hb
    exact mem_inside.mpr (by tauto)
  have ht : tip v e ∈ board g S x := tip_mem.mpr ⟨hv,he,Or.inl hi⟩
  rw [if_neg hb,decide_eq_true_eq]
  refine ⟨fun h => ⟨ht,Classical.byContradiction fun hn => h (hfar ht hn).2⟩,?_⟩
  rintro ⟨_,h⟩ hf'
  rcases he'.2 with h₁|h₂
  · rw [← h₁,hf',site] at h
    exact he'.1 h.symm
  have hh := (hf _ (tip_mem.mpr ⟨(mem_inside.mp hi).1,star_ends.mpr ⟨he'.1,Or.inl rfl⟩,
    Or.inl hi⟩)).2.1
  rw [hf'] at hh
  rw [← h₂,hh,site] at h
  exact he'.1 h

/-- A matching fixes the ports. It gives degree two off the selected set
and even degree on that set. -/
theorem even_at_selected (hp : Partners (flexible U) (board g S x)) :
    ∃ y : E → Bool, (∀ e ∈ border g S, y e = x e) ∧
      ∀ v ∈ S, Even (star g v ∩ color y true).card ∧
        (v ∉ U → (star g v ∩ color y true).card = 2) := by
  obtain ⟨f,hf⟩ := hp
  let y e := if e ∈ border g S then x e else decide (f (tip (g e).1 e) ≠ tip (g e).2 e)
  refine ⟨y,fun e he => if_pos he,fun v hv => ?_⟩
  let T := (star g v ∩ color y true).image (tip v)
  let D : Finset (Chip V E) := {seat v false,seat v true}
  have hT : T.card = (star g v ∩ color y true).card :=
    card_image_of_injective _ (fun _ _ h => (Chip.tip.inj h).2)
  have hD : D.card = 2 := by simp [D]
  have hd : Disjoint D T := by simp [D,T]
  have hm (t) : t ∈ D ∪ T ↔ t ∈ board g S x ∧ site t = v ∧ site (f t) = v := by
    cases t with
    | seat w i =>
      by_cases hw : w = v
      · subst w
        have hs : site (f (seat v i)) = v := by
          rcases (hf (seat v i) (seat_mem.mpr hv)).2.2 with ha|ha
          · cases h : f (seat v i) with
            | seat => rw [h] at ha; exact False.elim ha
            | tip => rw [h] at ha;exact Eq.symm ha
          exact ha.2.1.symm
        cases i <;> simp [D,T,hv,hs,show ∀ b, site (seat v b : Chip V E) = v from fun _ => rfl]
      simp [D,T,site,hw,Ne.symm hw]
    | tip w i =>
      by_cases hw : w = v
      · subst w
        simp only [D,T,mem_union,mem_insert,mem_singleton,reduceCtorEq,false_or,mem_image,
          Chip.tip.injEq,true_and,exists_eq_right,mem_inter,color,mem_filter,mem_univ,site]
        constructor
        · exact fun h => (local_color hf hv h.1).mp h.2
        exact fun h => ⟨(tip_mem.mp h.1).2.1,(local_color hf hv (tip_mem.mp h.1).2.1).mpr h⟩
      simp [D,T,site,hw,Ne.symm hw]
  have hloc (t) (ht : t ∈ D ∪ T) :
      f t ∈ D ∪ T ∧ f (f t) = t ∧ flexible U t (f t) := by
    obtain ⟨h,h₁,h₂⟩ := (hm t).mp ht
    obtain ⟨hf₁,hf₂,hf₃⟩ := hf _ h
    exact ⟨(hm _).mpr ⟨hf₁,h₂,by rwa [hf₂]⟩,hf₂,hf₃⟩
  constructor
  · have h : ∑ _ ∈ D ∪ T, (1 : ZMod 2) = 0 :=
      sum_involution (fun t _ => f t) (fun _ _ => by decide)
        (fun t ht _ => Ne.symm (flexible_ne (hloc t ht).2.2))
        (fun t ht => (hloc t ht).1) (fun t ht => (hloc t ht).2.1)
    simp only [sum_const,nsmul_eq_mul,mul_one,ZMod.eq_zero_iff_even,
      card_union_of_disjoint hd,hD,hT,Nat.even_iff] at h
    rw [Nat.even_iff]
    omega
  intro hu
  have ha t (ht : t ∈ D ∪ T) : adjacent t (f t) :=
    (hloc t ht).2.2.resolve_right fun h => hu (((hm t).mp ht).2.1 ▸ h.1)
  have hn (t : Chip V E) (ht : t ∈ D ∪ T) : t ∈ D ↔ f t ∈ T := by
    have h := ha t ht
    have h' := (hloc t ht).1
    rcases mem_union.mp ht with ht|ht
    · refine iff_of_true ht ((mem_union.mp h').resolve_left fun hw => ?_)
      simp only [D,mem_insert,mem_singleton] at ht hw
      rcases ht with rfl|rfl <;> rcases hw with hw|hw <;> rw [hw] at h <;> exact h
    refine iff_of_false (fun hb => disjoint_left.mp hd hb ht) ?_
    intro ht'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨j,_,hj⟩ := mem_image.mp ht'
    rw [← hj] at h
    exact h.1 rfl
  rw [← hT,← hD]
  apply Eq.symm
  refine card_bij (fun t _ => f t) (fun t ht => (hn _ (mem_union_left _ ht)).mp ht)
    (fun t ht z hz h => ?_) (fun t ht => ?_)
  · change f t = f z at h
    rw [← (hloc t (mem_union_left _ ht)).2.1,← (hloc z (mem_union_left _ hz)).2.1,h]
  obtain ⟨hf',he,_⟩ := hloc t (mem_union_right _ ht)
  exact ⟨f t,(hn _ hf').mpr (he.symm ▸ ht),he⟩

/-- Recover the two colors from a perfect matching. -/
theorem two_at_each (hp : Partners adjacent (board g S x)) :
    ∃ y : E → Bool, (∀ e ∈ border g S, y e = x e) ∧
      ∀ v ∈ S, (star g v ∩ color y true).card = 2 := by
  obtain ⟨f,hf⟩ := hp
  have h : Partners (flexible ∅) (board g S x) :=
    ⟨f,fun t ht => (hf _ ht).imp_right fun hh => hh.imp_right Or.inl⟩
  obtain ⟨y,hy,hd⟩ := even_at_selected h
  exact ⟨y,hy,fun v hv => (hd _ hv).2 (not_mem_empty _)⟩

#print axioms even_at_selected
#print axioms two_at_each

end
end RailBridge.SixBlock
