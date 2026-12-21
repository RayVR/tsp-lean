import ForkGraph
import PriceSplice

/-!
# Connections at a split vertex

A repair on the new interior edge uses the two arms of the initial path.
Without that repair, one incident edge for each color suffices after root removal.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

def reopen (p : Fin 4 → E) (H : Finset (Smaller g v)) (R : Finset (Fin 4)) : Finset E :=
  R.image p ∪ (univ.filter fun d : Keep g v => Sum.inr d ∈ H).image Subtype.val

theorem Arms.reconnect (h : Arms g v p a)
    {x : Smaller g v → Bool} {H : Finset (Smaller g v)} {R : Finset (Fin 4)}
    (hr : Sum.inl true ∈ H → 2 ∈ R ∧ 3 ∈ R)
    (ht : ∀ b : Bool, ∃ i, i ≠ 0 ∧ (x (.inl (decide (i = 2 ∨ i = 3))) = b ∨ i ∈ R))
    (hc : ∀ b, Away (smooth g a) (a 0) (color x b ∪ H)) :
    ∀ b, Away g (a 0).val (color (x ∘ collapse g v p) b ∪ reopen p H R) := by
  intro b f hf
  have hu : v ≠ (a 0).val := Ne.symm (a 0).property
  have hi (i) (hi0 : i ≠ 0) (he : x (.inl (decide (i = 2 ∨ i = 3))) = b ∨ i ∈ R) :
      f v = f (a i).val := by
    have hne : (a i).val ≠ (a 0).val := fun he => hi0 (h.simple (Subtype.ext he))
    have hp : p i ∈ color (x ∘ collapse g v p) b ∪ reopen p H R := by
      rcases he with he|he
      · exact mem_union_left _ (by simpa only [color,mem_filter,mem_univ,true_and,
          Function.comp_apply,h.at_arm] using he)
      · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ he))
    have hh := hf (p i) hp
    rcases h.ends i with hi|hi <;> rw [hi] at hh
    · exact hh hu hne
    · exact (hh hne hu).symm
  have hrest : ∀ i j : Rest v, i ≠ a 0 → j ≠ a 0 → f i.val = f j.val := by
    apply hc b (fun i => f i.val)
    rintro (c|d) hd h1 h2
    · cases c
      · exact (h1 rfl).elim
      have hm : x (.inl true) = b ∨ Sum.inl true ∈ H := by simpa [color] using hd
      have h2' : f v = f (a 2).val := hi 2 (by decide) (hm.imp_right fun he => (hr he).1)
      have h3' : f v = f (a 3).val := hi 3 (by decide) (hm.imp_right fun he => (hr he).2)
      exact h2'.symm.trans h3'
    · apply hf d.val _ (fun he => h1 (Subtype.ext he)) (fun he => h2 (Subtype.ext he))
      rcases mem_union.mp hd with hd|hd
      · exact mem_union_left _ (by simpa only [color,mem_filter,Function.comp_apply,
          collapse_keep,mem_univ] using hd)
      · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
          ⟨mem_univ d,hd⟩)))
  obtain ⟨i,hi0,he⟩ := ht b
  have hall (w : V) (hw : w ≠ (a 0).val) : f w = f (a i).val := by
    by_cases hwv : w = v
    · exact hwv ▸ hi i hi0 he
    exact hrest ⟨w,hwv⟩ _ (fun eq => hw (congrArg Subtype.val eq)) (h.simple.ne hi0)
  exact fun j k hj hk => (hall j hj).trans (hall k hk).symm

def splitCost (w : E → ℝ) (q : ℝ) : Smaller g v → ℝ
  | .inl false => 0
  | .inl true => q
  | .inr d => w d.val

theorem Arms.payment (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (w : E → ℝ) (q : ℝ) (H : Finset (Smaller g v)) (R : Finset (Fin 4)) :
    6 * (∑ e ∈ reopen p H R, w e) - ∑ e, w e =
    6 * (∑ e ∈ H, splitCost w q e) - ∑ e : Smaller g v, splitCost w q e +
      6 * (∑ i ∈ R, w (p i)) - ∑ i, w (p i) + q - (if Sum.inl true ∈ H then 6 * q else 0) := by
  have hd : Disjoint (R.image p)
      ((univ.filter fun d : Keep g v => Sum.inr d ∈ H).image Subtype.val) := by
    rw [disjoint_left]
    intro e h1 h2
    obtain ⟨i,_,rfl⟩ := mem_image.mp h1
    obtain ⟨d,_,he⟩ := mem_image.mp h2
    have hm := congrArg (collapse g v p) he
    simp only [collapse_keep,h.at_arm,reduceCtorEq] at hm
  have he : ∑ d ∈ H, splitCost w q d =
      ∑ d : Smaller g v, if d ∈ H then splitCost w q d else 0 := by
    rw [← sum_filter]
    simp
  rw [reopen,sum_union hd,sum_image h.distinct.injOn,sum_image Subtype.val_injective.injOn,
    sum_filter,h.sum hl w,he,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_bool,Fintype.sum_bool]
  simp only [splitCost,ite_self]
  split <;> ring

#print axioms Arms.payment
end
end RailBridge.Paired

/-!
# Prices for the two new edges

The root edge has price zero.
The interior price accounts for the maximum charge without a repair.
The remaining inequality covers a repair that uses the interior edge.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- The test uses three interior prices and two state prices.
Only split one and the state with one color can occur. -/
def Affordable (w z : Fin 4 → ℝ) : Prop :=
  5 * max (z 1) (z 0 + 6 * min (w 1) (min (w 2) (w 3))) + max (z 1) (z 0) ≤ 6 * w 1

omit [Fintype E] [DecidableEq E] in
theorem Affordable.fee {w z : Fin 4 → ℝ} (h : Affordable w z) (hw : ∀ i, 0 ≤ w i) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ (b c : Bool) (paid : Prop) [Decidable paid],
      ∃ R : Finset (Fin 4), (paid → 2 ∈ R ∧ 3 ∈ R) ∧
        (∀ t : Bool, ∃ i : Fin 4, i ≠ 0 ∧ ((if i = 2 ∨ i = 3 then c else b) = t ∨ i ∈ R)) ∧
        z (if b = c then 0 else 1) + 6 * (∑ i ∈ R, w i) + q ≤
          ∑ i, w i + (if paid then 6 * q else 0) := by
  let μ := min (w 1) (min (w 2) (w 3))
  let M := max (z 1) (z 0 + 6 * μ)
  let W := w 1 + w 2 + w 3
  change 5 * M + max (z 1) (z 0) ≤ 6 * w 1 at h
  have h0 := hw 0
  have h2 := hw 2
  have h3 := hw 3
  have hm2 : μ ≤ w 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm : M ≤ max (z 1) (z 0) + 6 * μ := by
    have hn : 0 ≤ μ := le_min (hw 1) (le_min h2 h3)
    exact max_le (by linarith [le_max_left (z 1) (z 0)]) (by linarith [le_max_right (z 1) (z 0)])
  refine ⟨W - M,by unfold W; linarith,?_⟩
  intro b c paid hp
  rw [Fin.sum_univ_four]
  unfold W
  by_cases hd : paid
  · refine ⟨{2,3},by simp,fun _ => ⟨2,by decide,Or.inr (by simp)⟩,?_⟩
    rw [if_pos hd,sum_insert (by decide),sum_singleton]
    split <;> linarith [le_max_left (z 1) (z 0),le_max_right (z 1) (z 0)]
  by_cases hc : b = c
  · obtain ⟨i,hi,he⟩ : ∃ i : Fin 4, i ≠ 0 ∧ w i = μ := by
      unfold μ
      rcases min_choice (w 1) (min (w 2) (w 3)) with h1|h1
      · exact ⟨1,by decide,h1.symm⟩
      rcases min_choice (w 2) (w 3) with ha|ha
      · exact ⟨2,by decide,(h1.trans ha).symm⟩
      · exact ⟨3,by decide,(h1.trans ha).symm⟩
    refine ⟨{i},fun he => (hd he).elim,fun _ => ⟨i,hi,Or.inr (mem_singleton_self i)⟩,?_⟩
    rw [if_neg hd,if_pos hc,sum_singleton,he]
    have hM : z 0 + 6 * μ ≤ M := le_max_right _ _
    linarith
  refine ⟨∅,fun he => (hd he).elim,?_,?_⟩
  · intro t
    by_cases hb : b = t
    · exact ⟨1,by decide,Or.inl (by simpa using hb)⟩
    · exact ⟨2,by decide,Or.inl (by cases b <;> cases c <;> cases t <;> simp_all)⟩
  · rw [if_neg hd,if_neg hc,sum_empty]
    have hM : z 1 ≤ M := le_max_left _ _
    linarith

#print axioms Affordable.fee

end
end RailBridge.Paired
