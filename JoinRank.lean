import BridgeExchange

/-!
# Rank of a connected completion

Each free edge can merge at most two labels.
-/

namespace RailBridge

open Finset

noncomputable section

private def LabelConnected {V E Y : Type} (ends : E → V × V)
    (F : Finset E) (g : V → Y) : Prop :=
  ∀ f : V → Bool, (∀ i j, g i = g j → f i = f j) →
    (∀ e ∈ F, f (ends e).1 = f (ends e).2) → ∀ i j, f i = f j

private def mergeLabel {V Y : Type} [DecidableEq Y]
    (a b : Y) (g : V → Y) (v : V) : Y :=
  if g v = b then a else g v

private theorem image_merge_bound {V Y : Type} [Fintype V] [DecidableEq Y]
    (a b : Y) (g : V → Y) :
    (univ.image g).card ≤ (univ.image (mergeLabel a b g)).card + 1 := by
  calc
    (univ.image g).card ≤
        (insert b (univ.image (mergeLabel a b g))).card := by
      apply card_le_card
      intro x hx
      obtain ⟨v, -, rfl⟩ := mem_image.mp hx
      by_cases h : g v = b
      · simp [h]
      · exact mem_insert_of_mem (mem_image.mpr ⟨v, mem_univ _, by simp [mergeLabel, h]⟩)
    _ ≤ (univ.image (mergeLabel a b g)).card + 1 := card_insert_le _ _

/-- A map can identify each pair in `s` and keep `Fintype.card V - s.card` or more labels. -/
theorem finite_label_merge {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (s : Finset E) (f g : E → V) :
    ∃ h : V → V, (∀ e ∈ s, h (f e) = h (g e)) ∧
      Fintype.card V ≤ (Finset.univ.image h).card + s.card := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨id, by simp, ?_⟩
    simp
  | @insert e s he ih =>
    obtain ⟨h, hconst, hcard⟩ := ih
    let h' : V → V := fun v => if h v = h (f e) then h (g e) else h v
    refine ⟨h', ?_, ?_⟩
    · intro e' he'
      rcases Finset.mem_insert.mp he' with heq | he'
      · rw [heq]
        simp [h']
      · simp [h', hconst e' he']
    · have himage : (Finset.univ.image h).card ≤ (Finset.univ.image h').card + 1 :=
        image_merge_bound (h (g e)) (h (f e)) h
      rw [Finset.card_insert_of_not_mem he]
      omega

private theorem label_rank {V E Y : Type} [Fintype V] [DecidableEq Y] [DecidableEq E]
    (ends : E → V × V) (F : Finset E) (g : V → Y)
    (hconn : LabelConnected ends F g) :
    (univ.image g).card - 1 ≤ F.card := by
  induction F using Finset.induction generalizing g with
  | empty =>
      have hone : (univ.image g).card ≤ 1 := by
        rw [card_le_one]
        intro x hx y hy
        obtain ⟨i, -, rfl⟩ := mem_image.mp hx
        obtain ⟨j, -, rfl⟩ := mem_image.mp hy
        let f : V → Bool := fun v ↦ decide (g v = g i)
        have hfiber : ∀ u v, g u = g v → f u = f v := by
          intro u v huv
          simp only [f]
          rw [huv]
        have hij := hconn f hfiber (by simp) i j
        have hji : g j = g i := by simpa [f] using hij
        exact hji.symm
      simp only [card_empty]
      omega
  | @insert e F he ih =>
      let a := g (ends e).1
      let b := g (ends e).2
      let g' := mergeLabel a b g
      have hedge : g' (ends e).1 = g' (ends e).2 := by
        by_cases hab : a = b
        · simp [g', mergeLabel, a, b, hab]
        · simp [g', mergeLabel, a, b, hab]
      have hconn' : LabelConnected ends F g' := by
        intro f hfiber hF i j
        apply hconn f
        · intro u v huv
          exact hfiber u v (by simp [g', mergeLabel, huv])
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq
          · exact hfiber _ _ hedge
          · exact hF q hq
      have hi := ih g' hconn'
      have himage := image_merge_bound a b g
      change (univ.image (mergeLabel a b g)).card - 1 ≤ F.card at hi
      rw [card_insert_of_not_mem he]
      omega

theorem connected_rank {V E Y : Type} [Fintype V] [DecidableEq Y] [DecidableEq E]
    {ends : E → V × V} {S F : Finset E}
    (hconn : Connected ends (S ∪ F)) (g : V → Y)
    (hg : ∀ e ∈ S, g (ends e).1 = g (ends e).2) :
    (univ.image g).card - 1 ≤ F.card := by
  apply label_rank ends F g
  intro f hfiber hF i j
  apply hconn f
  intro e he
  rcases mem_union.mp he with he | he
  · exact hfiber _ _ (hg e he)
  · exact hF e he

theorem connected_rank_on {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {ends : E → V × V} {S F P : Finset E}
    (hconn : Connected ends (S ∪ F)) (g : V → V)
    (hg : ∀ e, e ∈ S ∨ e ∉ P → g (ends e).1 = g (ends e).2) :
    (univ.image g).card - 1 ≤ (F ∩ P).card := by
  let T := S ∪ (F \ P)
  have hdecomp : T ∪ (F ∩ P) = S ∪ F := by
    ext e
    simp [T]
    tauto
  apply connected_rank (ends := ends) (S := T) (F := F ∩ P) (by simpa [hdecomp] using hconn) g
  intro e he
  rcases mem_union.mp he with he | he
  · exact hg e (Or.inl he)
  · exact hg e (Or.inr (mem_sdiff.mp he).2)

#print axioms finite_label_merge
#print axioms connected_rank
#print axioms connected_rank_on

end
end RailBridge
