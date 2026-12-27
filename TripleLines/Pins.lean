import TripleLines.Expanders

/-!
# The three edges in a join

The remaining graph can pay for all separated pins.
On the colored side an equality case cannot charge all three
edges at the same label tuple.
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E]
    {g : E ⊕ Fin 3 → V × V} {k : E ⊕ Fin 3 → Fin 4}
variable {Y : Type} [DecidableEq Y]

private theorem binary_pins [DecidableEq V] (hs : spread g) (h6 : SixCuts g)
    (h4 : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f) (f : V → Bool) :
    boundary (g ∘ Sum.inr) f ≤ boundary (g ∘ Sum.inl) f := by
  have hadd : boundary g f = boundary (g ∘ Sum.inl) f + boundary (g ∘ Sum.inr) f := by
    simp [boundary,Fintype.sum_sum_type]
  by_cases hn : PathSubtour.Nonconstant f
  · have hh := h4 f hn
    have ht : boundary (g ∘ Sum.inr) f ≤ 3 :=
      (changes_bool _ _).symm.le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
    by_cases h : ∀ b, 2 ≤ minority f b
    · have := (six_iff _).mp h6 f h
      omega
    push_neg at h
    obtain ⟨b,hb⟩ := h
    rw [minority_card] at hb
    obtain ⟨v,hv⟩ : ∃ v, f v ≠ b := by
      obtain ⟨x,y,hxy⟩ := hn
      by_contra! hh
      exact hxy ((hh x).trans (hh y).symm)
    have he : univ.filter (fun x => f x ≠ b) = {v} :=
      eq_singleton_iff_unique_mem.mpr ⟨by simp [hv],by
        intro w hw
        by_contra hw'
        have := one_lt_card.mpr ⟨w,hw,v,by simp [hv],hw'⟩
        omega⟩
    have hv' (w) (hw : w ≠ v) : f w = b := by
      by_contra hw'
      have : w ∈ univ.filter (fun x => f x ≠ b) := by simp [hw']
      exact hw (by simpa [he] using this)
    obtain ⟨i,h₁,h₂⟩ := hs v
    have hlt : changes (g ∘ Sum.inr) f ⊂ univ :=
      ssubset_iff_of_subset (subset_univ _) |>.mpr ⟨i,mem_univ _,by
        simp [changes,hv' _ h₁,hv' _ h₂]⟩
    have ht' := card_lt_card hlt
    rw [card_univ,Fintype.card_fin,changes_bool] at ht'
    omega
  unfold PathSubtour.Nonconstant at hn
  push_neg at hn
  have he : changes (g ∘ Sum.inr) f = ∅ := by
    ext i
    simp [changes,hn _ (g (.inr i)).2]
  rw [← changes_bool,he,card_empty]
  omega

private theorem count_labels {D : Type} [Fintype D] (h : D → V × V) (f : V → Y) :
    (∑ y ∈ univ.image f, boundary h (fun v => decide (f v = y))) =
      2 * (changes h f).card := by
  simp only [boundary,changes,card_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : f (h e).1 = f (h e).2
  · simp [he,jump]
  have hh (y) : jump (decide (f (h e).1 = y)) (decide (f (h e).2 = y)) =
      (if f (h e).1 = y then 1 else 0) + (if f (h e).2 = y then 1 else 0) := by
    by_cases h₁ : f (h e).1 = y <;> by_cases h₂ : f (h e).2 = y <;> simp_all [jump]
  rw [if_pos he]
  simp only [hh,sum_add_distrib,sum_ite_eq]
  simp [mem_image_of_mem _ (mem_univ _)]

/-- A label change across a removed edge costs at least one change elsewhere. -/
theorem pin_bound [DecidableEq V] (hs : spread g) (h6 : SixCuts g)
    (h4 : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f) (f : V → Y) :
    (changes (g ∘ Sum.inr) f).card ≤ (changes (g ∘ Sum.inl) f).card := by
  have h := sum_le_sum (s := univ.image f) (fun y _ =>
    binary_pins hs h6 h4 (fun v => decide (f v = y)))
  rw [count_labels,count_labels] at h
  omega

#print axioms pin_bound

variable [DecidableEq V] [DecidableEq E]

/-- A test that charges all three edges at one tuple of labels
has a fifth spare edge. This applies even if the tuple class is disconnected. -/
theorem WideTriples.pin_price (hw : WideTriples g k) (hp : Proper g k)
    (hk : Function.Injective (fun i => k (.inr i))) (hs : spread g) (h6 : SixCuts g)
    (f : Fin 3 × Bool → V → Y)
    (hf : ∀ i, Flat g (color (cut k i.1) i.2) (f i)) :
    let c (x) i := f i x
    let A := (changes (g ∘ Sum.inl) c).card
    let R := (changes (g ∘ Sum.inr) c).card
    (∑ i, deficit (f i)) = 0 ∨
      2 * (∑ i, deficit (f i)) + 4 ≤ A + R ∧
      (R = 3 → ∀ y, (∀ i, c (g (.inr i)).1 = y ∨ c (g (.inr i)).2 = y) →
        2 * (∑ i, deficit (f i)) + 4 < A + R) := by
  classical
  intro c A R
  let l (v) : ↥(univ.image c) := ⟨c v,mem_image_of_mem _ (mem_univ v)⟩
  have hl : Function.Surjective l := by
    rintro ⟨y,hy⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact ⟨x,rfl⟩
  have he : Flat g (changes g c)ᶜ l := by
    intro e h
    apply Subtype.ext
    simpa [changes] using h
  have hc : (changes g c).card = A + R := by
    simp only [A,R,changes,card_filter,Fintype.sum_sum_type,Function.comp_apply]
  have h := four_spare hp hw (g (.inr 0)).1 hl he (f := f) (fun i => ⟨hf i,by
    intro u v huv
    exact congrFun (congrArg Subtype.val huv) i⟩)
  rw [hc] at h
  refine h.imp_right fun h' => ⟨h'.1,fun hR y hy => lt_of_le_of_ne h'.1 fun heq => ?_⟩
  have he' (i : Fin 3) : c (g (.inr i)).1 ≠ c (g (.inr i)).2 := by
    have hh : changes (g ∘ Sum.inr) c = univ := eq_univ_of_card _ (by
      rw [Fintype.card_fin]; exact hR)
    exact (mem_filter.mp (show i ∈ changes (g ∘ Sum.inr) c by rw [hh]; exact mem_univ _)).2
  have hY : y ∈ univ.image c := by
    rcases hy 0 with h|h
    · exact mem_image.mpr ⟨_,mem_univ _,h⟩
    exact mem_image.mpr ⟨_,mem_univ _,h⟩
  let j : ↥(univ.image c) := ⟨y,hY⟩
  let U := block l j
  have hu (v) : v ∈ U ↔ c v = y := by rw [mem_block]; exact Subtype.ext_iff
  have hb (i) : Sum.inr i ∈ border g U := by
    apply mem_border.mpr
    rw [hu,hu]
    rcases hy i with h|h
    · exact fun hh => he' i (h.trans (hh.mp h).symm)
    exact fun hh => he' i ((hh.mpr h).trans h.symm)
  have hn : (border g U).card ≠ 4 := by
    let b v := decide (v ∈ U)
    have hall : changes (g ∘ Sum.inr) b = univ := by
      ext i
      simp only [changes,mem_filter,mem_univ,true_and,Function.comp_apply,b]
      simpa using (mem_border.mp (hb i))
    have hdom := binary_pins hs h6 (hw.quartic hp).cuts b
    rw [← changes_bool,hall,card_univ,Fintype.card_fin] at hdom
    rw [card_border_boundary]
    change boundary g b ≠ 4
    have hh : boundary g b = boundary (g ∘ Sum.inl) b + (changes (g ∘ Sum.inr) b).card := by
      rw [changes_bool]
      simp [boundary,Fintype.sum_sum_type]
    rw [hall,card_univ,Fintype.card_fin] at hh
    omega
  have hl' : (univ : Finset (Fin 3)).card ≤ ((border g U).image k).card := by
    apply card_le_card_of_injOn _ _ hk.injOn
    exact fun i _ => mem_image_of_mem k (hb i)
  rw [card_univ,Fintype.card_fin] at hl'
  exact (by decide : ¬ 3 ≤ 2) (hl'.trans (h'.2 heq j hn))

#print axioms WideTriples.pin_price

end
end RailBridge.PairRank
