import CubicShores.Paint

/-!
# Sides, complements and small cuts
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {B : Finset E}

theorem Proper.of_width (w : 0 < width X Y) : Proper A X Y := by
  have hn : X ≠ Y := by
    rintro rfl
    simp [width] at w
  constructor
  · by_contra h
    rw [not_or] at h
    exact hn ((not_nonempty_iff_eq_empty.mp h.1).trans (not_nonempty_iff_eq_empty.mp h.2).symm)
  · exact or_iff_not_imp_left.mpr fun h hy => hn ((not_not.mp h).trans hy.symm)

theorem Proper.compl (hx : X ⊆ A) (hy : Y ⊆ A) (h : Proper A X Y) :
    Proper A (A \ X) (A \ Y) := by
  constructor
  · exact h.2.imp (fun hn => sdiff_nonempty.mpr fun hs => hn (Subset.antisymm hx hs))
      (fun hn => sdiff_nonempty.mpr fun hs => hn (Subset.antisymm hy hs))
  · exact h.1.imp (fun ⟨e,he⟩ hh => (mem_sdiff.mp (hh.symm ▸ hx he : e ∈ A \ X)).2 he)
      (fun ⟨e,he⟩ hh => (mem_sdiff.mp (hh.symm ▸ hy he : e ∈ A \ Y)).2 he)

theorem width_comm (X Y : Finset E) : width X Y = width Y X := Nat.add_comm _ _

theorem diff_opp (_hx : X ⊆ A) (hy : Y ⊆ A) : (A \ X) \ (A \ Y) = Y \ X := by
  ext e
  simp only [mem_sdiff]
  have hy' : e ∈ Y → e ∈ A := fun h => hy h
  tauto

theorem width_opp (hx : X ⊆ A) (hy : Y ⊆ A) :
    width (A \ X) (A \ Y) = width X Y := by
  rw [width, diff_opp hx hy, diff_opp hy hx, add_comm]
  rfl

theorem Side.full (h : Side A p X) (hp : Stars A p 3) :
    X.card = (X.image p).card * 3 := (hp.restrict h).total

theorem Side.minus (hx : Side A p X) (hu : Side A p U) (hp : Stars A p 3) :
    Side A p (X \ U) := by
  have he : X \ U = X ∩ (A \ U) := by
    ext e
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.1,hx.sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  exact he.symm ▸ hx.inter (hu.compl hp)

theorem four_counts (h : Cubic A p q) (hx : Side A p X) (hy : Side A q Y)
    (hw : width X Y = 4) :
    (X \ Y).card = 2 ∧ (Y \ X).card = 2 ∧ X.card = Y.card := by
  obtain ⟨h₁,h₂⟩ := side_count X Y
  have h₃ := hx.full h.left
  have h₄ := hy.full h.right
  unfold width at hw
  omega

theorem three_counts (h : Cubic A p q) (hx : Side A p X) (hy : Side A q Y)
    (hw : width X Y = 3) : (Y ⊆ X ∧ (X \ Y).card = 3) ∨ (X ⊆ Y ∧ (Y \ X).card = 3) := by
  obtain ⟨h₁,h₂⟩ := side_count X Y
  have h₃ := hx.full h.left
  have h₄ := hy.full h.right
  unfold width at hw
  have : (X \ Y).card = 0 ∨ (Y \ X).card = 0 := by omega
  rcases this with h'|h'
  · exact Or.inr ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h'), by omega⟩
  exact Or.inl ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h'), by omega⟩

/-- A nontrivial cut of size three has more than one vertex on each side. -/
def Small (A : Finset E) (p q : E → Finset E) (X Y : Finset E) : Prop :=
  Side A p X ∧ Side A q Y ∧ width X Y = 3 ∧ 3 < X.card + Y.card ∧
    3 < (A \ X).card + (A \ Y).card

def Brace (A : Finset E) (p q : E → Finset E) : Prop :=
  ∀ X Y, ¬Small A p q X Y

theorem Small.opp (h : Cubic A p q) (hs : Small A p q X Y) :
    Small A p q (A \ X) (A \ Y) := by
  obtain ⟨hx,hy,hw,ha,hb⟩ := hs
  refine ⟨hx.compl h.left,hy.compl h.right,(width_opp hx.sub hy.sub).trans hw,hb,?_⟩
  rwa [sdiff_sdiff_eq_self hx.sub,sdiff_sdiff_eq_self hy.sub]

end CubicShores
