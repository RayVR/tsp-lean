import SixMarks.Restriction
import LinkPaths.Coordination

/-!
# Six marks on three connected classes

Select one label for each mark. For each omitted label there is
a connected partition. At most one mark can change color. If it
changes, its initial label must be the omitted label.
-/

namespace RailBridge.SixMarks
open Finset

open FiveMarks Precolor

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {p : E → Fin 3} {M : Finset E}

/-- The labels are fixed. Each omission can use a separate partition. -/
def Omit (g : E → V × V) (M : Finset E) (z : E → Fin 3) : Prop :=
  ∀ r, ∃ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
    (∀ e ∈ M, z e ≠ r → q e = z e) ∧ (M.filter fun e => q e ≠ z e).card ≤ 1

private theorem balanced (n : Fin 3 → ℕ) (hs : n 0 + n 1 + n 2 = 6)
    (hb : ∀ i j, n i ≤ n j + 1) :
    ∃ u : Equiv.Perm (Fin 3), ∀ i, n (u i) = Fintype.card {j // start j = i} := by
  have size : ∀ i, Fintype.card {j // start j = i} = 2 := by decide +kernel
  have h₁ := hb 0 1
  have h₂ := hb 0 2
  have h₃ := hb 1 0
  have h₄ := hb 1 2
  have h₅ := hb 2 0
  have h₆ := hb 2 1
  refine ⟨Equiv.refl _,fun i => ?_⟩
  rw [size]
  fin_cases i <;> simp <;> omega

private theorem label {y : Labels} {t : Fin 15}
    (h : ∀ i j, y i = y j ↔ pair t i = pair t j) (r : Fin 3) :
    ∃ a, ∀ j, pair t j = a → y j = r := by
  choose k hk using covers t
  have hi : Function.Injective (y ∘ k) := by
    intro i j he
    exact (hk i).symm.trans (((h _ _).mp he).trans (hk j))
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hi r
  exact ⟨a,fun j hj => ((h j (k a)).mpr (hj.trans (hk a).symm)).trans ha⟩

theorem six (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : M.card ≤ 6) : SlotRule (Omit g M) := by
  by_cases h : M.card ≤ 5
  · refine (five hp h).mono ?_
    rintro z ⟨q,hq,he⟩ r
    refine ⟨q,hq,fun e hu _ => he e hu,?_⟩
    rw [filter_false_of_mem (fun e hu => not_not.mpr (he e hu))]
    simp
  obtain ⟨p',m,hp',hi,hM,he⟩ := assign start balanced hp (show M.card = 6 by omega)
  obtain ⟨x,hx⟩ := one_code hp' he hi
  obtain ⟨s,hs⟩ := arrange x
  apply local_groups (a := group s) hi (fits s)
  intro z u hu hz hd r
  obtain ⟨t,ht,hy⟩ := pattern (s := s) (y := z ∘ m) hu hz hd
  obtain ⟨a,ha⟩ := label hy r
  obtain ⟨d,w,hw,T,hT,ht'⟩ := hs t ht a
  obtain ⟨q,hq,hq'⟩ := hx d (word w) T hT ht'
  obtain ⟨hr,hw'⟩ := option_labels hw
  have hmd : z (m d) = r := ha d hr
  let L := univ.image (m ∘ keep d)
  have hl : ∀ e ∈ L, ∀ f ∈ L, z e = z f → q e = q f := by
    intro e hu f hv h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    simp only [Function.comp_apply,hq']
    exact hw' _ _ ((hy _ _).mp h)
  obtain ⟨v,hv,hv'⟩ := refine_marks hq hl
  have agree (e) (he : e ∈ M) (hne : e ≠ m d) : v e = z e := by
    apply hv'
    rw [← hM] at he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,rfl⟩ := ((keep_spec d).2 i).mp (fun h => hne (congrArg m h))
    exact mem_image_of_mem (m ∘ keep d) (mem_univ j)
  refine ⟨v,hv,fun e hu hn => agree e hu (fun h => hn (h ▸ hmd)),?_⟩
  have sub : (M.filter fun e => v e ≠ z e) ⊆ {m d} := by
    intro e he
    obtain ⟨hu,hn⟩ := mem_filter.mp he
    exact mem_singleton.mpr (by by_contra h; exact hn (agree e hu h))
  exact (card_le_card sub).trans (by simp)

#print axioms six

/-- A group can have marks in several graphs. One choice of distinct
labels for the groups works in each graph and for each omission. -/
theorem across_pieces {B J : Type} [Fintype B] [DecidableEq B]
    {F W : B → Type} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    {G : ∀ i, F i → W i × W i} {P : ∀ i, F i → Fin 3}
    {A : ∀ i, Finset (F i)} {Z : J → Finset (Sigma F)}
    (hp : ∀ i j, Connected (G i) (univ.filter fun e => P i e = j))
    (hm : ∀ i, (A i).card ≤ 6)
    (hz : ∀ j, (Z j).card ≤ 3)
    (hd : ∀ i j, ∀ e ∈ Z i, e ∈ Z j → i = j) :
    ∃ z : ∀ i, F i → Fin 3, (∀ i, Omit (G i) (A i) (z i)) ∧
      ∀ j, Set.InjOn (fun e : Sigma F => z e.1 e.2) (Z j) :=
  SlotRule.family (by decide) (fun i => six (hp i) (hm i)) hz hd

#print axioms across_pieces

end RailBridge.SixMarks
