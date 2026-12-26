import CubicSignCount

/-!
# Pairs of corner colors on cubic graphs

Use the binary plane as a palette of four colors. At each vertex,
color the three corners differently. The pair for an incidence
consists of the unused color and the color of the opposite corner.
The adjacent corners have the complementary pair.
-/

namespace RailBridge.CubicSigns
open Finset Module Paired Binary
noncomputable section
local notation "𝔽" => ZMod 2

/-- The two pairs agree on a zero edge and are disjoint on a one edge. -/
def Fits (b : 𝔽) (t x u y : Tint) : Prop :=
  if b = 0 then ({t,x} : Finset Tint) = {u,y} else Disjoint ({t,x} : Finset Tint) {u,y}

/-- Determinant with a fixed first argument. -/
def normal (x : Tint) : Dual 𝔽 Tint where
  toFun y := x.1 * y.2 + x.2 * y.1
  map_add' y z := by
    simp only [Prod.fst_add,Prod.snd_add,mul_add]
    ac_rfl
  map_smul' a y := by
    simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul]
    ring

theorem normal_ne {x : Tint} (hx : x ≠ 0) : normal x ≠ 0 := by
  intro he
  have h₁ := LinearMap.congr_fun he (0,1)
  have h₂ := LinearMap.congr_fun he (1,0)
  apply hx
  exact Prod.ext (by simpa [normal] using h₁) (by simpa [normal] using h₂)

theorem normal_add (x y : Tint) : normal (x + y) = normal x + normal y := by
  apply LinearMap.ext
  intro z
  simp [normal,add_mul]
  ring

private theorem parallel {t x u y : Tint} (ht : t ≠ x) (hu : u ≠ y)
    (b : 𝔽) (h : Fits b t x u y) : t + x = u + y := by
  have he (a b : Tint) (hab : a ≠ b) : ∑ z ∈ ({a,b} : Finset Tint), z = a + b := by
    simp [hab]
  unfold Fits at h
  split at h
  · rw [← he t x ht,← he u y hu,h]
  have hall : ({t,x} : Finset Tint) ∪ {u,y} = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint h]
    simp [ht,hu,Binary.Tint, ZMod.card]
  have hs : ∑ w : Tint, w = 0 := by decide
  rw [← hall,sum_union h,he _ _ ht,he _ _ hu] at hs
  exact add_right_cancel (hs.trans (CharTwo.add_self_eq_zero (u+y)).symm)

/-- A matched pair of corner sets gives the same nonzero difference at each end.
The determinant gives the prescribed sign. -/
theorem fits_iff {t x u y : Tint} (ht : t ≠ x) (hu : u ≠ y) (b : 𝔽) :
    Fits b t x u y ↔ t + x = u + y ∧ normal (t + x) (t + u) = b := by
  by_cases he : t + x = u + y
  · have hn : normal (t + x) (t + u) = 0 ↔ t = u ∨ x = u := by
      change (t+x).1 * (t+u).2 + (t+x).2 * (t+u).1 = 0 ↔ _
      exact (show ∀ a b c : Tint, a ≠ b →
        ((a+b).1 * (a+c).2 + (a+b).2 * (a+c).1 = 0 ↔ a = c ∨ b = c)
        by decide) t x u ht
    have hh : t = u ↔ x = y := by
      constructor
      · rintro rfl
        exact add_left_cancel he
      · rintro rfl
        exact add_right_cancel he
    have hk : x = u ↔ t = y := by
      rw [add_comm t] at he
      constructor
      · rintro rfl
        exact add_left_cancel he
      · rintro rfl
        exact add_right_cancel he
    rw [and_iff_right he]
    unfold Fits
    split
    next hb =>
      rw [hb,hn]
      constructor
      · intro h
        have : u ∈ ({t,x} : Finset Tint) := h.symm ▸ (show u ∈ ({u,y} : Finset Tint) by simp)
        simpa [eq_comm] using this
      · rintro (h|h)
        · rw [hh.mp h,h]
        · rw [hk.mp h,h,pair_comm]
    next hb =>
      have heq : ∀ z : 𝔽, z = b ↔ z ≠ 0 := by revert b; decide
      rw [heq, ne_eq,hn]
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, mem_insert,
        mem_singleton, ← hh, ← hk]
      tauto
  exact iff_of_false (fun h => he (parallel ht hu b h)) (fun h => he h.1)

variable {V E : Type} [Fintype E] [DecidableEq V] {g : E → V × V}
    {f : E → Tint} {b : E → 𝔽} {d : V → E → Tint}

/-- A proper edge coloring by the three nonzero colors. -/
def Tait (g : E → V × V) (f : E → Tint) : Prop :=
  (∀ e, f e ≠ 0) ∧ ∀ v, Set.InjOn f (star g v)

/-- At a vertex with three distinct corner colors this sum is the fourth color. -/
def missing (g : E → V × V) (d : V → E → Tint) (v : V) : Tint :=
  ∑ e ∈ star g v, d v e

/-- The edge index at a vertex denotes the corner opposite that edge.
A fixed zero outside the star counts each coloring once. -/
def Signed (g : E → V × V) (b : E → 𝔽) (d : V → E → Tint) : Prop :=
  (∀ v e, e ∉ star g v → d v e = 0) ∧
  (∀ v, Set.InjOn (d v) (star g v)) ∧
  ∀ e, Fits (b e) (missing g d (g e).1) (d (g e).1 e)
    (missing g d (g e).2) (d (g e).2 e)

theorem Tait.sum (hf : Tait g f) (hd : ∀ v, (star g v).card = 3) (v : V) :
    ∑ e ∈ star g v, f e = 0 := by
  have hi : (star g v).image f = univ.erase 0 := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨e,_,rfl⟩ := mem_image.mp hc
      exact mem_erase.mpr ⟨hf.1 e, mem_univ _⟩
    rw [card_image_of_injOn (hf.2 v),hd]
    decide
  rw [← sum_image (f := fun a => a) (hf.2 v), hi]
  decide

variable [DecidableEq E]

theorem Tait.flow (hf : Tait g f) (hd : ∀ v, (star g v).card = 3) (v : V) :
    ∑ e ∈ star g v, normal (f e) = 0 := by
  have h := hf.sum hd v
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp (hd v)
  simp only [he, sum_insert (by simp [hxy,hxz] : x ∉ ({y,z} : Finset E)),
    sum_insert (by simp [hyz] : y ∉ ({z} : Finset E)),sum_singleton] at h ⊢
  rw [← normal_add, ← normal_add, h]
  exact LinearMap.ext fun _ => by simp [normal]

theorem unused (h : ∀ v, Set.InjOn (d v) (star g v)) (hd : ∀ v, (star g v).card = 3) (v : V)
    {e : E} (he : e ∈ star g v) : missing g d v ≠ d v e := by
  have hu (x y z : Tint) (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
      x + (y + z) ≠ x ∧ x + (y + z) ≠ y ∧ x + (y + z) ≠ z := by
    revert x y z
    decide
  obtain ⟨x,y,z,hxy,hxz,hyz,hs⟩ := card_eq_three.mp (hd v)
  have hi := h v
  rw [hs] at hi
  have hk := hu (d v x) (d v y) (d v z)
    (fun he => hxy (hi (by simp) (by simp) he))
    (fun he => hxz (hi (by simp) (by simp) he))
    (fun he => hyz (hi (by simp) (by simp) he))
  simp [hs] at he
  simp [missing,hs,hxy,hxz,hyz]
  rcases he with rfl|rfl|rfl
  · exact hk.1
  · exact hk.2.1
  exact hk.2.2

#print axioms fits_iff
end
end RailBridge.CubicSigns
