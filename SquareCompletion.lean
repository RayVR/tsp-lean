import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic

/-!
# Extension of the distance-three relation between two parity classes

There are four positions in each class. A pair of rows at distance four
must have complementary sets of neighbors. Fill the vacant columns
without a third neighbor or a cycle of length four or six.
-/

namespace FractionalCuts
open Finset

/-- A bipartite graph with maximum degree two and no cycles of length four or six. -/
structure SquareRules {X Y : Type} (R : X → Y → Prop) : Prop where
  row : ∀ i a b c, R i a → R i b → R i c → a = b ∨ a = c ∨ b = c
  col : ∀ j a b c, R a j → R b j → R c j → a = b ∨ a = c ∨ b = c
  rect : ∀ a b c d, R a c → R a d → R b c → R b d → a = b ∨ c = d
  hex : ∀ a b c i j k, R a j → R a k → R b i → R b k → R c i → R c j →
    a = b ∨ a = c ∨ b = c ∨ i = j ∨ i = k ∨ j = k

theorem SquareRules.transpose {X Y : Type} {R : X → Y → Prop} (h : SquareRules R) :
    SquareRules (fun j i => R i j) := by
  refine ⟨h.col,h.row,?_,?_⟩
  · intro a b c d ha hb hc hd
    exact (h.rect c d a b ha hc hb hd).symm
  intro a b c i j k ha hb hc hd he hf
  have := h.hex i j k a b c hc he ha hf hb hd
  tauto

private theorem SquareRules.pull {X Y A B : Type} {R : X → Y → Prop} (h : SquareRules R)
    {f : A → X} {g : B → Y} (hf : Function.Injective f) (hg : Function.Injective g) :
    SquareRules (fun i j => R (f i) (g j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i a b c h₁ h₂ h₃
    simpa only [hg.eq_iff] using h.row _ _ _ _ h₁ h₂ h₃
  · intro j a b c h₁ h₂ h₃
    simpa only [hf.eq_iff] using h.col _ _ _ _ h₁ h₂ h₃
  · intro a b c d h₁ h₂ h₃ h₄
    simpa only [hf.eq_iff,hg.eq_iff] using h.rect _ _ _ _ h₁ h₂ h₃ h₄
  intro a b c i j k h₁ h₂ h₃ h₄ h₅ h₆
  simpa only [hf.eq_iff,hg.eq_iff] using h.hex _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆

private def bitEdge (i j : Bool × Bool) : Prop :=
  i.2 = if i.1 then j.1 else j.2

private lemma bit_rules : SquareRules bitEdge := by
  constructor <;> rintro ⟨a,b⟩ ⟨c,d⟩ <;>
    cases a <;> cases c <;> revert b d <;> unfold bitEdge <;> decide

namespace SquareRules

variable {R P : Fin 4 → Fin 4 → Prop} {S : Finset (Fin 4)}

private theorem size_bound {A : Finset (Fin 4)}
    (h : ∀ a b c, a ∈ A → b ∈ A → c ∈ A → a = b ∨ a = c ∨ b = c) : A.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hgt
  exact (h a b c ha hb hc).elim hab (fun e => e.elim hac hbc)

private theorem row_bound (h : SquareRules R) (S : Finset (Fin 4)) (x : Fin 4)
    [DecidablePred (R x)] : (S.filter (R x)).card ≤ 2 := by
  exact size_bound fun a b c ha hb hc =>
    h.row x a b c (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2

private theorem pair_slot {D : Finset (Fin 4)} (h : D.card = 2) :
    ∀ a b c, a ∈ D → b ∈ D → c ∈ D → a = b ∨ a = c ∨ b = c := by
  intro a b c ha hb hc
  by_contra! ht
  have := two_lt_card.mpr ⟨a,ha,b,hb,c,hc,ht⟩
  omega

private theorem one_pair (h : SquareRules R) {x y : Fin 4} (hne : x ≠ y)
    (hcomp : ∀ j ∈ S, R x j ↔ ¬ R y j) :
    ∃ T, SquareRules T ∧ (∀ a j, j ∈ S → (T a j ↔ R a j)) ∧ (∀ j, T x j ↔ ¬ T y j) := by
  classical
  let X := S.filter (R x)
  let Y := S.filter (R y)
  have hsub : X ⊆ Yᶜ := by
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    exact mem_compl.mpr fun hy => (hcomp j hj).mp hx (mem_filter.mp hy).2
  have hsize : 2 ≤ Yᶜ.card := by
    have hY : Y.card ≤ 2 := h.row_bound S y
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨D,hX,hY,hD⟩ := exists_subsuperset_card_eq hsub (h.row_bound S x) hsize
  let T (a j : Fin 4) := if a = x then j ∈ D else if a = y then j ∈ Dᶜ else j ∈ S ∧ R a j
  have hsrc (j) (hj : j ∈ S) : j ∈ D ↔ R x j := by
    exact ⟨fun h₁ => (hcomp j hj).mpr fun h₂ =>
      (mem_compl.mp (hY h₁)) (mem_filter.mpr ⟨hj,h₂⟩),
      fun h₁ => hX (mem_filter.mpr ⟨hj,h₁⟩)⟩
  have hold (a j) (hj : j ∈ S) : T a j ↔ R a j := by
    by_cases hx : a = x
    · subst a
      simpa [T] using hsrc j hj
    by_cases hy : a = y
    · subst a
      simp [T,hx,hsrc j hj,hcomp j hj]
    simp [T,hx,hy,hj]
  have hthin {a b j} (hab : a ≠ b) (ha : T a j) (hb : T b j) : j ∈ S := by
    by_contra hn
    simp only [T,mem_compl,hn,false_and] at ha hb
    split_ifs at ha hb <;> subst_vars <;> contradiction
  refine ⟨T,⟨?_,?_,?_,?_⟩,hold,fun j => by simp [T,hne.symm]⟩
  · intro a i j k hi hj hk
    by_cases ax : a = x
    · subst a
      simp only [T,if_true] at hi hj hk
      exact pair_slot hD _ _ _ hi hj hk
    by_cases ay : a = y
    · subst a
      have hDc : Dᶜ.card = 2 := by simp [card_compl,hD]
      simp only [T,if_neg ax,if_true] at hi hj hk
      exact pair_slot hDc _ _ _ hi hj hk
    simp only [T,if_neg ax,if_neg ay] at hi hj hk
    exact h.row _ _ _ _ hi.2 hj.2 hk.2
  · intro j a b c ha hb hc
    by_cases he : a = b
    · exact Or.inl he
    have hj := hthin he ha hb
    exact h.col j a b c ((hold _ _ hj).mp ha) ((hold _ _ hj).mp hb) ((hold _ _ hj).mp hc)
  · intro a b c d hac had hbc hbd
    by_cases he : a = b
    · exact Or.inl he
    have hc := hthin he hac hbc
    have hd := hthin he had hbd
    exact h.rect _ _ _ _ ((hold _ _ hc).mp hac) ((hold _ _ hd).mp had)
      ((hold _ _ hc).mp hbc) ((hold _ _ hd).mp hbd)
  intro a b c i j k haj hak hbi hbk hci hcj
  by_cases hab : a = b
  · exact Or.inl hab
  by_cases hac : a = c
  · exact Or.inr (Or.inl hac)
  by_cases hbc : b = c
  · exact Or.inr (Or.inr (Or.inl hbc))
  have hi := hthin hbc hbi hci
  have hj := hthin hac haj hcj
  have hk := hthin hab hak hbk
  exact h.hex _ _ _ _ _ _ ((hold _ _ hj).mp haj) ((hold _ _ hk).mp hak)
    ((hold _ _ hi).mp hbi) ((hold _ _ hk).mp hbk) ((hold _ _ hi).mp hci) ((hold _ _ hj).mp hcj)

private theorem two_pairs (h : SquareRules R) {x y u v : Fin 4}
    (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (h₁ : ∀ j ∈ S, R x j ↔ ¬ R y j) (h₂ : ∀ j ∈ S, R u j ↔ ¬ R v j) :
    ∃ T, SquareRules T ∧ (∀ a j, j ∈ S → (T a j ↔ R a j)) ∧
      (∀ j, T x j ↔ ¬ T y j) ∧ (∀ j, T u j ↔ ¬ T v j) := by
  classical
  let code (j : Fin 4) := (decide (R x j), decide (R u j))
  have hinj : Set.InjOn code ↑S := by
    intro i hi j hj he
    obtain ⟨hx,hu⟩ : (R x i ↔ R x j) ∧ (R u i ↔ R u j) := by
      simpa [code] using he
    have hcommon (a b : Fin 4) (hc : ∀ j ∈ S, R a j ↔ ¬ R b j) (he : R a i ↔ R a j) :
        ∃ s, (s = a ∨ s = b) ∧ R s i ∧ R s j := by
      by_cases ha : R a i
      · exact ⟨a,Or.inl rfl,ha,he.mp ha⟩
      exact ⟨b,Or.inr rfl,by simpa [hc i hi] using ha,
        by simpa [hc j hj] using (mt he.mpr ha)⟩
    obtain ⟨a,ha,hai,haj⟩ := hcommon _ _ h₁ hx
    obtain ⟨b,hb,hbi,hbj⟩ := hcommon _ _ h₂ hu
    apply (h.rect _ _ _ _ hai haj hbi hbj).resolve_left
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
  obtain ⟨g,hg⟩ := exists_equiv_extend_of_card_eq
    (show Fintype.card (Fin 4) = (univ : Finset (Bool × Bool)).card by decide)
    (subset_univ (S.image code)) hinj
  let col (j) := (g j).val
  have hc : Function.Injective col := fun _ _ he => g.injective (Subtype.ext he)
  let f (i : Fin 4) := if i = x then (true,true) else if i = y then (true,false)
    else if i = u then (false,true) else (false,false)
  have fx : f x = (true,true) := by simp [f]
  have fy : f y = (true,false) := by simp [f,hxy.symm]
  have fu : f u = (false,true) := by simp [f,hxu.symm,hyu.symm]
  have fv : f v = (false,false) := by simp [f,hxv.symm,hyv.symm,huv.symm]
  have hf : Function.Injective f := by
    apply ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_,by decide⟩).1
    rintro ⟨a,b⟩
    cases a <;> cases b
    · exact ⟨v,fv⟩
    · exact ⟨u,fu⟩
    · exact ⟨y,fy⟩
    exact ⟨x,fx⟩
  refine ⟨_,bit_rules.pull hf hc,?_,fun j => by simp [fx,fy,bitEdge],
    fun j => by simp [fu,fv,bitEdge]⟩
  intro a j hj
  have hj' : col j = code j := hg j hj
  obtain ⟨q,r,hqr⟩ : ∃ q r, f a = (q,r) := ⟨_,_,rfl⟩
  cases q <;> cases r
  · have := hf (hqr.trans fv.symm)
    subst a
    simp [fv,hj',bitEdge,code,h₂ j hj]
  · have := hf (hqr.trans fu.symm)
    subst a
    simp [fu,hj',bitEdge,code]
  · have := hf (hqr.trans fy.symm)
    subst a
    simp [fy,hj',bitEdge,code,h₁ j hj]
  have := hf (hqr.trans fx.symm)
  subst a
  simp [fx,hj',bitEdge,code]

/-- Fill all vacant columns. Each edge of the row matching then selects
one of its two rows in each column. -/
theorem complete_columns (h : SquareRules R) (S : Finset (Fin 4)) (P : Fin 4 → Fin 4 → Prop)
    (hs : ∀ i j, P i j → P j i) (hd : ∀ i, ¬ P i i)
    (hm : ∀ i j l, P i j → P i l → j = l)
    (ha : ∀ i j, P i j → ∀ k ∈ S, R i k ↔ ¬ R j k) :
    ∃ T, SquareRules T ∧ (∀ i j, j ∈ S → (T i j ↔ R i j)) ∧
      ∀ i j, P i j → ∀ k, T i k ↔ ¬ T j k := by
  by_cases he : ∃ x y, P x y
  · obtain ⟨x,y,hp⟩ := he
    have hxy : x ≠ y := by rintro rfl; exact hd _ hp
    have hyx := hs x y hp
    have hrev {T : Fin 4 → Fin 4 → Prop} {i j : Fin 4}
        (ht : ∀ k, T i k ↔ ¬ T j k) (k) : T j k ↔ ¬ T i k := by simp [ht k]
    by_cases hu : ∃ u v, P u v ∧ x ≠ u ∧ y ≠ u
    · obtain ⟨u,v,hu,hxu,hyu⟩ := hu
      have huv : u ≠ v := by rintro rfl; exact hd _ hu
      have hv := hs _ _ hu
      have hxv : x ≠ v := by rintro rfl; exact hyu (hm _ _ _ hp hv)
      have hyv : y ≠ v := by rintro rfl; exact hxu (hm _ _ _ hyx hv)
      obtain ⟨T,hT,hS,h₁,h₂⟩ := h.two_pairs hxy hxu hxv hyu hyv huv (ha x y hp) (ha u v hu)
      refine ⟨T,hT,hS,?_⟩
      intro i j hij
      have hall : ({x,y,u,v} : Finset (Fin 4)) = univ := by
        apply eq_univ_of_card
        simp [hxy,hxu,hxv,hyu,hyv,huv]
      have hi : i = x ∨ i = y ∨ i = u ∨ i = v := by
        simpa only [mem_insert,mem_singleton] using (hall.symm ▸ mem_univ i :
          i ∈ ({x,y,u,v} : Finset (Fin 4)))
      rcases hi with rfl | rfl | rfl | rfl
      · rw [hm _ _ _ hij hp]
        assumption
      · rw [hm _ _ _ hij hyx]
        exact hrev h₁
      · rw [hm _ _ _ hij hu]
        assumption
      rw [hm _ _ _ hij hv]
      exact hrev h₂
    obtain ⟨T,hT,hS,hxy'⟩ := h.one_pair hxy (ha x y hp)
    refine ⟨T,hT,hS,?_⟩
    intro i j hij
    by_cases hx : x = i
    · subst i
      rw [hm _ _ _ hij hp]
      assumption
    have hy : y = i := Classical.byContradiction fun hn => hu ⟨i,j,hij,hx,hn⟩
    subst i
    rw [hm _ _ _ hij hyx]
    exact hrev hxy'
  exact ⟨R,h,fun _ _ _ => Iff.rfl,fun i j hij => (he ⟨i,j,hij⟩).elim⟩

end SquareRules
end FractionalCuts
