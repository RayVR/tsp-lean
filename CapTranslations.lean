import CapColors

/-!
# Translation on a pair of short words

A cut has at least two sides in each word. Its sides on one
word determine its sides on the other. Translate the two sets
of colors so no row misses any cut.
-/

namespace RailBridge.CapWord.Klein
open Finset Binary

variable {I J : Type}
    {x : I → Tint} {y : J → Tint}
    {D : Finset I → Finset J → Prop}

/-- The crossing sets of two words that both span the labels. -/
structure Coupled (D : Finset I → Finset J → Prop) : Prop where
  left : ∀ {A B}, D A B → 2 ≤ A.card
  right : ∀ {A B}, D A B → 2 ≤ B.card
  first : ∀ {A B C}, D A B → D A C → B = C
  second : ∀ {A B C}, D A C → D B C → A = B

theorem Coupled.swap (h : Coupled D) : Coupled (fun B A => D A B) :=
  ⟨fun h' => h.right h',fun h' => h.left h',
   fun h₁ h₂ => h.second h₁ h₂,fun h₁ h₂ => h.first h₁ h₂⟩

def Miss (x : I → Tint) (t : Tint) (b r : Fin 3) (A : Finset I) : Prop :=
  ∀ i ∈ A, useSide (x i + t) b r = 0

def Joins (D : Finset I → Finset J → Prop) (x : I → Tint) (y : J → Tint) : Prop :=
  ∃ (t : Tint) (b : Fin 3) (u : Tint) (d : Fin 3),
    ∀ A B, D A B → ∀ r, Miss x t b r A → Miss y u d r B → False

theorem Joins.swap (h : Joins D x y) : Joins (fun B A => D A B) y x := by
  obtain ⟨t,b,u,d,h⟩ := h
  exact ⟨u,d,t,b,fun _ _ hd r hy hx => h _ _ hd r hx hy⟩

variable [Fintype I] {A : Finset I} {r s t b : Fin 3}

private theorem ordinary (hx : ∀ i, x i ≠ 0) (hm : Miss x 0 b r A) :
    A ⊆ sides x (color r) := by
  intro i hi
  exact mem_sides.mpr (by simpa [hx i] using (side_zero _ _ _ _).mp (hm i hi))

private theorem chosen (hm : Miss x (color t) r r A)
    (he : color r + color t = color s) : A ⊆ sides x (color s) := by
  intro i hi
  exact mem_sides.mpr (by simpa [he] using (side_zero _ _ _ _).mp (hm i hi))

private theorem fixed (hx : ∀ i, x i ≠ 0) (hm : Miss x (color t) b t A) :
    A ⊆ sides x (color t) := by
  intro i hi
  exact mem_sides.mpr (by
    have h := (side_zero _ _ _ _).mp (hm i hi)
    rw [twice] at h
    exact (h.resolve_left (hx i)).1)

private theorem avoid (h : 2 ≤ A.card) (hs : (sides x (color r)).card ≤ 2)
    (hm : A ⊆ sides x (color r)) : A = sides x (color r) :=
  eq_of_subset_of_card_le hm (hs.trans h)

private theorem small (h : 2 ≤ A.card) (hs : (sides x (color r)).card ≤ 1)
    (hm : A ⊆ sides x (color r)) : False :=
  (by decide : ¬ (2 : ℕ) ≤ 1) (h.trans ((card_le_card hm).trans hs))

private theorem forced (h : 2 ≤ A.card) (ha : A = sides x (color r)) (hne : r ≠ t)
    {b} (hm : Miss x (color t) b r A) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have he : x i = color r := mem_sides.mp (ha ▸ hi : i ∈ sides x (color r))
  have hc := (side_zero _ _ _ _).mp (hm i hi)
  rw [he] at hc
  rcases hc with hc | hc
  · exact color_ne t (by simpa using hc.symm)
  exact hne (color_inj hc.1)

variable [Fintype J]

/-- Both words omit zero. Switch two rows on one word if a cut fails. -/
private theorem absent_both (h : Coupled D)
    (hx : ∀ i, x i ≠ 0) (hx' : ∀ r, (sides x (color r)).card ≤ 2)
    (hy : ∀ j, y j ≠ 0) (hy' : ∀ r, (sides y (color r)).card ≤ 2)
    (hw : (sides x (color t)).card ≤ 1) : Joins D x y := by
  by_cases hg : ∀ A B, D A B → ∀ r, Miss x 0 0 r A → Miss y 0 0 r B → False
  · exact ⟨0,0,0,0,hg⟩
  push_neg at hg
  obtain ⟨A,B,hd,r,h₁,h₂,_⟩ := hg
  have ha := avoid (h.left hd) (hx' r) (ordinary hx h₁)
  have hb := avoid (h.right hd) (hy' r) (ordinary hy h₂)
  have hrt : r ≠ t := by
    rintro rfl
    exact small (h.left hd) hw (ordinary hx h₁)
  obtain ⟨s,hsr,hst⟩ := third _ _ hrt
  refine ⟨color t,s,0,0,?_⟩
  intro C F hf a hu hv
  rcases one_of _ _ _ hrt hsr hst a with he | he | he <;> subst a
  · have he := avoid (h.right hf) (hy' _) (ordinary hy hv)
    rw [← hb] at he
    subst F
    exact forced (h.left hf) ((h.second hf hd).trans ha) hrt hu
  · exact small (h.left hf) hw (fixed hx hu)
  have he := avoid (h.left hf) (hx' _) (chosen hu (complete _ _ _ hst hsr hrt.symm))
  rw [← ha] at he
  subst C
  have hf' := (h.first hf hd).trans hb
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h.right hf))
  exact hsr (color_inj ((mem_sides.mp (ordinary hy hv hj)).symm.trans
    (mem_sides.mp (hf' ▸ hj : j ∈ sides y (color r)))))

variable [DecidableEq I] [DecidableEq J]

private theorem pair_miss (hx : ∀ r, (sides x (color r)).card ≤ 1)
    (h : 2 ≤ A.card) (hm : Miss x (color t) b r A)
    (he : color r + color t = color s) :
    A = sides x (color s) ∪ sides x (color t) := by
  refine eq_of_subset_of_card_le ?_ ((card_union_le _ _).trans
    ((Nat.add_le_add (hx s) (hx t)).trans h))
  intro i hi
  have hh := (side_zero _ _ _ _).mp (hm i hi)
  rw [he] at hh
  exact mem_union.mpr (hh.imp mem_sides.mpr (fun ht => mem_sides.mpr ht.1))

omit [DecidableEq I] in
/-- Switch two rows on the word that uses four colors.
Only one row can fail. A switch on the other word repairs it. -/
private theorem absent_one (h : Coupled D)
    (hx : ∀ i, x i ≠ 0) (hx' : ∀ r, (sides x (color r)).card ≤ 2)
    (hy : ∀ r, (sides y (color r)).card ≤ 1)
    (hw : (sides x (color t)).card ≤ 1) : Joins D x y := by
  obtain ⟨r,hrt⟩ := exists_ne t
  obtain ⟨s,hsr,hst⟩ := third _ _ hrt
  have hst' := complete _ _ _ hst hsr hrt.symm
  have hrt' := complete _ _ _ hrt hsr.symm hst.symm
  by_cases hg : ∃ A B, D A B ∧ Miss x 0 0 s A ∧ Miss y (color t) r s B
  · obtain ⟨A,B,hd,h₁,h₂⟩ := hg
    have ha := avoid (h.left hd) (hx' s) (ordinary hx h₁)
    have hb := pair_miss hy (h.right hd) h₂ hst'
    refine ⟨color t,s,color t,r,?_⟩
    intro C F hf a hu hv
    rcases one_of _ _ _ hrt hsr hst a with he | he | he <;> subst a
    · exact small (h.right hf) (hy s) (chosen hv hrt')
    · exact small (h.left hf) hw (fixed hx hu)
    have he := pair_miss hy (h.right hf) hv hst'
    rw [← hb] at he
    subst F
    exact forced (h.left hf) ((h.second hf hd).trans ha) hst hu
  refine ⟨0,0,color t,r,?_⟩
  intro A B hd a hu hv
  rcases one_of _ _ _ hrt hsr hst a with he | he | he <;> subst a
  · exact small (h.right hd) (hy s) (chosen hv hrt')
  · exact small (h.left hd) hw (ordinary hx hu)
  exact hg ⟨A,B,hd,hu,hv⟩

private theorem pair_cut (h : Coupled D) (hx : ∀ r, (sides x (color r)).card ≤ 1)
    (hy : ∀ r, (sides y (color r)).card ≤ 1) (hn : ¬ Joins D x y) (hrt : r ≠ t) :
    D (sides x (color r) ∪ sides x (color t)) (sides y (color r) ∪ sides y (color t)) := by
  obtain ⟨s,hsr,hst⟩ := third _ _ hrt
  by_contra hd
  refine hn ⟨color t,r,color r,t,?_⟩
  intro A B hf a hu hv
  rcases one_of _ _ _ hrt hsr hst a with he | he | he <;> subst a
  · exact small (h.left hf) (hx s) (chosen hu (complete _ _ _ hrt hsr.symm hst.symm))
  · exact small (h.right hf) (hy s) (chosen hv (complete _ _ _ hrt.symm hst.symm hsr.symm))
  have ha := pair_miss hx (h.left hf) hu (complete _ _ _ hst hsr hrt.symm)
  have hb := pair_miss hy (h.right hf) hv (complete _ _ _ hsr hst hrt)
  rw [union_comm] at hb
  exact hd (ha ▸ hb ▸ hf)

private theorem disjoint_pair (h : 2 ≤ A.card) (ha : A = sides x (color r) ∪ sides x (color s))
    (hrt : r ≠ t) (hst : s ≠ t) (hm : Miss x (color t) b t A) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have he := (side_zero _ _ _ _).mp (hm i hi)
  rw [twice] at he
  rw [ha] at hi
  simp only [mem_union,mem_sides] at hi
  rcases hi with hi | hi <;> rw [hi] at he
  · exact hrt (color_inj (he.resolve_left (color_ne _)).1)
  exact hst (color_inj (he.resolve_left (color_ne _)).1)

/-- A failure for each choice of third row forces three cuts.
Each then excludes a failure when the two bonuses use the same row. -/
private theorem four_both (h : Coupled D) (hx : ∀ r, (sides x (color r)).card ≤ 1)
    (hy : ∀ r, (sides y (color r)).card ≤ 1) : Joins D x y := by
  by_contra hn
  apply hn
  refine ⟨color 0,2,color 1,2,?_⟩
  intro A B hd r hu hv
  rcases (show ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 by decide) r with rfl | rfl | rfl
  · have hb := pair_miss hy (h.right hd) hv (show color 0 + color 1 = color 2 by decide)
    subst B
    have ha := h.second hd (pair_cut h hx hy hn (by decide))
    exact disjoint_pair (h.left hd) ha (by decide) (by decide) hu
  · have ha := pair_miss hx (h.left hd) hu (show color 1 + color 0 = color 2 by decide)
    subst A
    have hb := h.first hd (pair_cut h hx hy hn (by decide))
    exact disjoint_pair (h.right hd) hb (by decide) (by decide) hv
  exact small (h.left hd) (hx 1) (chosen hu (by decide))

/-- The words can use different translations. Each word can use
a single row for all its doubled sides. -/
theorem Coupled.translations {V : Type} {U : Word I V} {W : Word J V}
    (h : Coupled D) (hi : Fintype.card I ≤ 5) (hj : Fintype.card J ≤ 5)
    (hx : ∀ i, x i ≠ x (U.next i)) (hy : ∀ j, y j ≠ y (W.next j)) : Joins D x y := by
  obtain ⟨a,ha⟩ := normalize hi hx
  obtain ⟨b,hb⟩ := normalize hj hy
  have hg : Joins D (fun i => x i + a) (fun j => y j + b) := by
    rcases ha with ⟨h₁,h₂,w,hw⟩ | h₁ <;> rcases hb with ⟨h₃,h₄,v,hv⟩ | h₃
    · exact absent_both h h₁ h₂ h₃ h₄ hw
    · exact absent_one h h₁ h₂ h₃ hw
    · exact (absent_one h.swap h₃ h₄ h₁ hv).swap
    exact four_both h h₁ h₃
  obtain ⟨t,u,p,q,hg⟩ := hg
  refine ⟨a+t,u,b+p,q,?_⟩
  simpa only [Miss,add_assoc] using hg

#print axioms Coupled.translations

end RailBridge.CapWord.Klein
