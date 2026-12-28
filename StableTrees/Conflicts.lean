import StableTrees.Intersect

/-!
# Spanning sets with forbidden pairs

Use one vertex as a pivot. Discard its neighbors one at a time.
Each link needs one less unit of depth.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {T U : Finset E}
    {R : E → E → Prop} {a b : E} {k : ℕ}

omit [Fintype E] [DecidableEq E] in
def Stable (R : E → E → Prop) (T : Finset E) :=
  ∀ x ∈ T, ∀ y ∈ T, ¬R x y

omit [Fintype E] [DecidableEq E] in
theorem Stable.sub {S : Finset E} (h : Stable R T) (hs : S ⊆ T) : Stable R S :=
  fun _ hx _ hy => h _ (hs hx) _ (hs hy)

omit [Fintype E] in
theorem stable_insert (h : Symmetric R) (h0 : ∀ x, ¬R x x) :
    Stable R (insert b T) ↔ Stable R T ∧ ∀ x ∈ T, ¬R b x := by
  constructor
  · exact fun hs => ⟨hs.sub (subset_insert _ _),fun x hx =>
      hs b (mem_insert_self _ _) x (mem_insert_of_mem hx)⟩
  rintro ⟨hs,ht⟩ x hx y hy
  rcases mem_insert.mp hx with hx'|hx'
  · subst x
    rcases mem_insert.mp hy with hy'|hy'
    · subst y; exact h0 _
    exact ht _ hy'
  rcases mem_insert.mp hy with hy'|hy'
  · subst y
    exact fun ha => ht _ hx' (h ha)
  exact hs x hx' y hy'

def away (R : E → E → Prop) (T : Finset E) (a : E) := by
  classical
  exact T.filter fun x => x ≠ a ∧ ¬R a x

omit [Fintype E] in
@[simp] theorem mem_away : b ∈ away R T a ↔ b ∈ T ∧ b ≠ a ∧ ¬R a b := by
  classical
  exact mem_filter

private def face (R : E → E → Prop) (T : Finset E) (S : Finset (E × Bool)) :=
  Stable R (takeSide true S) ∧ takeSide true S ⊆ T ∧ takeSide false S ⊆ ∅

private theorem depth_step (h : Symmetric R) (h0 : ∀ x, ¬R x x) (hb : b ∈ T)
    (hd : Depth (Stable R) (T.erase b) (k+1))
    (hl : Depth (Stable R) (away R T b) k) : Depth (Stable R) T (k+1) := by
  have hdel : (fun S => face R T S ∧ (b,true) ∉ S) = face R (T.erase b) := by
    ext S
    unfold face
    rw [side_erase]
    tauto
  have hlink : (fun S => face R T (insert (b,true) S) ∧ (b,true) ∉ S) =
      face R (away R T b) := by
    ext S
    unfold face
    rw [take_insert,take_false,stable_insert h h0,insert_subset_iff]
    constructor
    · rintro ⟨⟨⟨hs,hn⟩,⟨_,ht⟩,hf⟩,he⟩
      exact ⟨hs,fun x hx => mem_away.mpr ⟨ht hx,by rintro rfl; exact he (mem_take.mp hx),
        hn _ hx⟩,hf⟩
    rintro ⟨hs,ht,hf⟩
    exact ⟨⟨⟨hs,fun _ hx => (mem_away.mp (ht hx)).2.2⟩,
      ⟨hb,fun _ hx => (mem_away.mp (ht hx)).1⟩,hf⟩,
      fun he => (mem_away.mp (ht (mem_take.mpr he))).2.1 rfl⟩
  change Fills (face R T) (k+1)
  apply fills_step (b,true)
  · rw [hdel]; exact hd
  · rw [hlink,Nat.add_sub_cancel]; exact hl
  intro S hs
  unfold face at hs ⊢
  rw [take_insert,take_false] at hs
  exact ⟨hs.1.sub (subset_insert _ _),(subset_insert _ _).trans hs.2.1,hs.2.2⟩

private theorem pivot (h : Symmetric R) (h0 : ∀ x, ¬R x x) (ha : a ∈ T)
    (hl : ∀ b ∈ T, R a b → ∀ U, away R (away R T a) b ⊆ U → U ⊂ T →
      Depth (Stable R) U k) : Depth (Stable R) T (k+1) := by
  suffices ∀ W : Finset E, W ⊆ T → a ∈ W → away R T a ⊆ W →
      Depth (Stable R) W (k+1) from this T Subset.rfl ha (fun _ hx => (mem_away.mp hx).1)
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro hw ha' haway
    by_cases hne : ∃ b ∈ W, R a b
    · obtain ⟨b,hb,hab⟩ := hne
      have hne : a ≠ b := by rintro rfl; exact h0 _ hab
      apply depth_step h h0 hb
      · refine ih _ (erase_ssubset hb) ((erase_subset _ _).trans hw)
          (mem_erase.mpr ⟨hne,ha'⟩) (fun x hx => mem_erase.mpr ⟨?_,haway hx⟩)
        rintro rfl
        exact (mem_away.mp hx).2.2 hab
      · refine hl b (hw hb) hab _ ?_ ⟨fun _ hx => hw (mem_away.mp hx).1,?_⟩
        · intro x hx
          exact mem_away.mpr ⟨haway (mem_away.mp hx).1,(mem_away.mp hx).2⟩
        exact fun hsub => (mem_away.mp (hsub (hw hb))).2.1 rfl
    apply fills_cone (a,true)
    intro S hs _
    obtain ⟨hs,ht,hf⟩ := hs
    rw [take_insert,take_false,stable_insert h h0]
    exact ⟨⟨hs,fun x hx he => hne ⟨x,ht hx,he⟩⟩,insert_subset ha' ht,hf⟩

/-- A score falls by at most one after removal of the two closed neighborhoods. -/
theorem depth (h : Symmetric R) (h0 : ∀ x, ¬R x x)
    (w : Finset E → ℕ) (hw : Monotone w) (hz : w ∅ = 0)
    (hp : ∀ T, T.Nonempty → ∃ a ∈ T, ∀ b ∈ T, R a b →
      w T ≤ w (away R (away R T a) b) + 1)
    (T : Finset E) : Depth (Stable R) T (w T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    cases ht : w T with
    | zero => exact fills_zero _
    | succ k =>
      obtain ⟨a,ha,hp⟩ := hp T (nonempty_iff_ne_empty.mpr (by rintro rfl; omega))
      apply pivot h h0 ha
      intro b hb hab U hu hlt
      exact Fills.mono (ih _ hlt) (by have := hp b hb hab; have := hw hu; omega)


end
end RailBridge.StableTrees
