import ForkGraph
import PriceSplice

/-!
# Connections at a split vertex

A repair on the new interior edge can use one arm if the new edges have different colors.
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
# One repair arm at a split vertex with two colors

Suppose the two smaller edges at the split vertex have different colors. One of the arms `p 2`, `p 3` is sufficient as the repair that replaces
the old interior edge.

For the color of the interior edge, the two arms have that color. For the other color,
the arm `p 1` connects `v`. If the two arms `p 2` and `p 3` each fail alone, the two
failing cuts have a sum that respects all smaller edges and separates `a 1` from `a 2`.
-/

namespace RailBridge.Paired
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- If the two smaller edges at `v` have different colors, one of the arms `p 2`, `p 3`
is a sufficient repair at `v` for the two colors. -/
theorem Arms.one_repair (h : Arms g v p a)
    {x : Smaller g v → Bool} {H : Finset (Smaller g v)}
    (hc : ∀ b, Away (smooth g a) (a 0) (color x b ∪ H))
    (hne : x (.inl false) ≠ x (.inl true)) :
    ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧
      ∀ b, Away g (a 0).val (color (x ∘ collapse g v p) b ∪ reopen p H {j}) := by
  have hu : v ≠ (a 0).val := Ne.symm (a 0).property
  -- An arm that is in the color or in the repair set makes `v` and its end equal.
  have harm : ∀ (b : Bool) (R : Finset (Fin 4)) (f : V → Bool),
      (∀ e ∈ color (x ∘ collapse g v p) b ∪ reopen p H R,
        (g e).1 ≠ (a 0).val → (g e).2 ≠ (a 0).val → f (g e).1 = f (g e).2) →
      ∀ i : Fin 4, i ≠ 0 → (x (.inl (decide (i = 2 ∨ i = 3))) = b ∨ i ∈ R) →
        f v = f (a i).val := by
    intro b R f hf i hi0 he
    have hne' : (a i).val ≠ (a 0).val := fun he => hi0 (h.simple (Subtype.ext he))
    have hp : p i ∈ color (x ∘ collapse g v p) b ∪ reopen p H R := by
      rcases he with he|he
      · exact mem_union_left _ (by simpa only [color,mem_filter,mem_univ,true_and,
          Function.comp_apply,h.at_arm] using he)
      · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ he))
    have hh := hf (p i) hp
    rcases h.ends i with hi|hi <;> rw [hi] at hh
    · exact hh hu hne'
    · exact (hh hne' hu).symm
  -- A cut of the larger graph respects each kept edge of the smaller graph.
  have hkeep : ∀ (b : Bool) (R : Finset (Fin 4)) (f : V → Bool),
      (∀ e ∈ color (x ∘ collapse g v p) b ∪ reopen p H R,
        (g e).1 ≠ (a 0).val → (g e).2 ≠ (a 0).val → f (g e).1 = f (g e).2) →
      ∀ d : Keep g v, Sum.inr d ∈ color x b ∪ H →
        (smooth g a (.inr d)).1 ≠ a 0 → (smooth g a (.inr d)).2 ≠ a 0 →
          f (smooth g a (.inr d)).1.val = f (smooth g a (.inr d)).2.val := by
    intro b R f hf d hd h1 h2
    apply hf d.val _ (fun he => h1 (Subtype.ext he)) (fun he => h2 (Subtype.ext he))
    rcases mem_union.mp hd with hd|hd
    · exact mem_union_left _ (by simpa only [color,mem_filter,Function.comp_apply,
        collapse_keep,mem_univ] using hd)
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
        ⟨mem_univ d,hd⟩)))
  -- A cut that respects the interior edge and connects `v` is constant.
  have hlift : ∀ (b : Bool) (R : Finset (Fin 4)) (f : V → Bool),
      (∀ e ∈ color (x ∘ collapse g v p) b ∪ reopen p H R,
        (g e).1 ≠ (a 0).val → (g e).2 ≠ (a 0).val → f (g e).1 = f (g e).2) →
      (Sum.inl true ∈ color x b ∪ H → f (a 2).val = f (a 3).val) →
      (∃ i : Fin 4, i ≠ 0 ∧ f v = f (a i).val) →
        ∀ j k, j ≠ (a 0).val → k ≠ (a 0).val → f j = f k := by
    rintro b R f hf h23 ⟨i,hi0,hi⟩
    have hrest : ∀ i j : Rest v, i ≠ a 0 → j ≠ a 0 → f i.val = f j.val := by
      apply hc b (fun i => f i.val)
      rintro (c|d) hd h1 h2
      · cases c
        · exact (h1 rfl).elim
        · exact h23 hd
      · exact hkeep b R f hf d hd h1 h2
    have hall (w : V) (hw : w ≠ (a 0).val) : f w = f (a i).val := by
      by_cases hwv : w = v
      · rw [hwv]
        exact hi
      exact hrest ⟨w,hwv⟩ _ (fun eq => hw (congrArg Subtype.val eq)) (h.simple.ne hi0)
    exact fun j k hj hk => (hall j hj).trans (hall k hk).symm
  -- The color of the interior edge: the two arms have that color.
  have hT : ∀ R : Finset (Fin 4),
      Away g (a 0).val (color (x ∘ collapse g v p) (x (.inl true)) ∪ reopen p H R) := by
    intro R f hf
    have h2 := harm _ R f hf 2 (by decide) (Or.inl (by simp))
    have h3 := harm _ R f hf 3 (by decide) (Or.inl (by simp))
    exact hlift _ R f hf (fun _ => h2.symm.trans h3) ⟨2,by decide,h2⟩
  have B1 : ∀ s t u w : Bool, Bool.xor s u = Bool.xor t w → s = t → u = w := by decide
  have B2 : ∀ s t u w : Bool, s ≠ t → u ≠ w → Bool.xor s u = Bool.xor t w := by decide
  -- The other color: the two arms cannot fail together.
  have key : ∀ f2 f3 : V → Bool,
      (∀ e ∈ color (x ∘ collapse g v p) (x (.inl false)) ∪ reopen p H {2},
        (g e).1 ≠ (a 0).val → (g e).2 ≠ (a 0).val → f2 (g e).1 = f2 (g e).2) →
      (∀ e ∈ color (x ∘ collapse g v p) (x (.inl false)) ∪ reopen p H {3},
        (g e).1 ≠ (a 0).val → (g e).2 ≠ (a 0).val → f3 (g e).1 = f3 (g e).2) →
      f2 (a 2).val ≠ f2 (a 3).val → f3 (a 2).val ≠ f3 (a 3).val → False := by
    intro f2 f3 hf2 hf3 n2 n3
    have e21 := harm _ _ f2 hf2 1 (by decide) (Or.inl (by simp))
    have e22 := harm _ _ f2 hf2 2 (by decide) (Or.inr (mem_singleton_self 2))
    have e31 := harm _ _ f3 hf3 1 (by decide) (Or.inl (by simp))
    have e33 := harm _ _ f3 hf3 3 (by decide) (Or.inr (mem_singleton_self 3))
    have hres : ∀ e ∈ color x (x (.inl false)) ∪ H,
        (smooth g a e).1 ≠ a 0 → (smooth g a e).2 ≠ a 0 →
          Bool.xor (f2 (smooth g a e).1.val) (f3 (smooth g a e).1.val) =
            Bool.xor (f2 (smooth g a e).2.val) (f3 (smooth g a e).2.val) := by
      rintro (c|d) hd h1 h2
      · cases c
        · exact (h1 rfl).elim
        · exact B2 _ _ _ _ n2 n3
      · exact congrArg₂ Bool.xor (hkeep _ _ f2 hf2 d hd h1 h2) (hkeep _ _ f3 hf3 d hd h1 h2)
    have hk : Bool.xor (f2 (a 1).val) (f3 (a 1).val) =
        Bool.xor (f2 (a 2).val) (f3 (a 2).val) :=
      hc (x (.inl false)) (fun i => Bool.xor (f2 i.val) (f3 i.val)) hres (a 1) (a 2)
        (h.simple.ne (by decide : (1 : Fin 4) ≠ 0)) (h.simple.ne (by decide : (2 : Fin 4) ≠ 0))
    have hk' : f3 (a 1).val = f3 (a 2).val := B1 _ _ _ _ hk (e21.symm.trans e22)
    exact n3 (hk'.symm.trans (e31.symm.trans e33))
  have hF : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧
      Away g (a 0).val (color (x ∘ collapse g v p) (x (.inl false)) ∪ reopen p H {j}) := by
    by_cases A3 : ∀ f3 : V → Bool,
        (∀ e ∈ color (x ∘ collapse g v p) (x (.inl false)) ∪ reopen p H {3},
          (g e).1 ≠ (a 0).val → (g e).2 ≠ (a 0).val → f3 (g e).1 = f3 (g e).2) →
        f3 (a 2).val = f3 (a 3).val
    · exact ⟨3,Or.inr rfl,fun f hf => hlift _ _ f hf (fun _ => A3 f hf)
        ⟨1,by decide,harm _ _ f hf 1 (by decide) (Or.inl (by simp))⟩⟩
    · obtain ⟨f3,A3'⟩ := not_forall.mp A3
      obtain ⟨hf3,n3⟩ := _root_.not_imp.mp A3'
      refine ⟨2,Or.inl rfl,fun f hf => hlift _ _ f hf (fun _ => ?_)
        ⟨1,by decide,harm _ _ f hf 1 (by decide) (Or.inl (by simp))⟩⟩
      by_contra n2
      exact key f f3 hf hf3 n2 n3
  obtain ⟨j,hj,hA⟩ := hF
  refine ⟨j,hj,fun b => ?_⟩
  have hB : ∀ s t b : Bool, s ≠ t → b = t ∨ b = s := by decide
  rcases hB _ _ b hne with rfl | rfl
  · exact hT {j}
  · exact hA

#print axioms Arms.one_repair

end RailBridge.Paired

/-!
# One repair arm together with the arm `p 1`

The two smaller edges at the split vertex can have equal colors. The arm `p 1` and one of the arms `p 2`, `p 3` are a sufficient repair.

The proof changes the color of the smaller edge at the root to the opposite of the color of
the interior edge. This edge has the deleted root as an end, thus the change keeps the
connection hypothesis. In the larger graph only `p 0` and `p 1` can change color. `p 0` is
at the root and `p 1` is a repair.
-/

namespace RailBridge.Paired
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- The arm `p 1` and one of the arms `p 2`, `p 3` are a sufficient repair at `v` for the
two colors of each row. -/
theorem Arms.extra_repair (h : Arms g v p a)
    {x : Smaller g v → Bool} {H : Finset (Smaller g v)}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ b, Away (smooth g a) (a 0) (color x b ∪ H)) :
    ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧
      ∀ b, Away g (a 0).val (color (x ∘ collapse g v p) b ∪ reopen p H {1,j}) := by
  have hS : ∀ (y : Smaller g v → Bool) (b : Bool) (e : Smaller g v),
      e ∈ color y b ↔ y e = b := fun y b e => by
    simp only [color,mem_filter,mem_univ,true_and]
  have hE : ∀ (y : E → Bool) (b : Bool) (e : E), e ∈ color y b ↔ y e = b := fun y b e => by
    simp only [color,mem_filter,mem_univ,true_and]
  -- The changed coloring of the smaller graph.
  obtain ⟨x',h0,h1,h2⟩ : ∃ x' : Smaller g v → Bool, x' (.inl false) = !(x (.inl true)) ∧
      x' (.inl true) = x (.inl true) ∧ ∀ d : Keep g v, x' (.inr d) = x (.inr d) :=
    ⟨fun e => match e with
      | .inl false => !(x (.inl true))
      | .inl true => x (.inl true)
      | .inr d => x (.inr d), rfl, rfl, fun _ => rfl⟩
  have hc' : ∀ b, Away (smooth g a) (a 0) (color x' b ∪ H) := by
    intro b f hf
    apply hc b f
    rintro (c|d) he n1 n2
    · cases c
      · exact (n1 rfl).elim
      · refine hf _ ?_ n1 n2
        rcases mem_union.mp he with he|he
        · exact mem_union_left _ ((hS x' b _).2 (h1.trans ((hS x b _).1 he)))
        · exact mem_union_right _ he
    · refine hf _ ?_ n1 n2
      rcases mem_union.mp he with he|he
      · exact mem_union_left _ ((hS x' b _).2 ((h2 d).trans ((hS x b _).1 he)))
      · exact mem_union_right _ he
  have B : ∀ c : Bool, (!c) ≠ c := by decide
  have hne : x' (.inl false) ≠ x' (.inl true) := by
    rw [h0,h1]
    exact B _
  obtain ⟨j,hj,hA⟩ := h.one_repair hc' hne
  have h23 : ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → (i = 2 ∨ i = 3) := by decide
  refine ⟨j,hj,fun b f hf => hA b f ?_⟩
  intro e he n1 n2
  refine hf e ?_ n1 n2
  rcases mem_union.mp he with he|he
  · have he' : x' (collapse g v p e) = b := (hE _ b _).1 he
    rcases h.cases hl e with ⟨d,rfl⟩|⟨i,rfl⟩
    · have hcp : collapse g v p d.val = .inr d := collapse_keep p d
      rw [hcp,h2] at he'
      refine mem_union_left _ ((hE _ b _).2 ?_)
      show x (collapse g v p d.val) = b
      rw [hcp]
      exact he'
    · by_cases hi0 : i = 0
      · subst hi0
        rcases h.ends 0 with hg|hg
        · exact (n2 (congrArg Prod.snd hg)).elim
        · exact (n1 (congrArg Prod.fst hg)).elim
      by_cases hi1 : i = 1
      · subst hi1
        exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_insert_self _ _)))
      have hcp : collapse g v p (p i) = .inl true := by
        rw [h.at_arm,decide_eq_true (h23 i hi0 hi1)]
      rw [hcp,h1] at he'
      refine mem_union_left _ ((hE _ b _).2 ?_)
      show x (collapse g v p (p i)) = b
      rw [hcp]
      exact he'
  · unfold reopen at he
    rcases mem_union.mp he with he|he
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_insert_of_mem hi)))
    · exact mem_union_right _ (mem_union_right _ he)

#print axioms Arms.extra_repair

end RailBridge.Paired

/-!
# Price of the repair at a split vertex

Only the arms contribute to the change in repair cost. A paid interior edge costs at most
the larger arm price. Equal colors add at most the minimum price of all three arms.
-/

namespace RailBridge.Paired
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

private theorem bool_third {s t b : Bool} (h1 : s ≠ t) (h2 : s ≠ b) : t = b := by
  revert h1 h2
  cases s <;> cases t <;> cases b <;> decide

/-- A repair of the smaller graph gives a repair of the initial graph. Its price on the arms
is at most the larger of the two arms of the interior edge, if that edge is a repair, plus the
cheapest of the three arms, if the two smaller edges at `v` have the same color. -/
theorem Arms.repair_charge (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {x : Smaller g v → Bool} {H : Finset (Smaller g v)}
    (hc : ∀ b, Away (smooth g a) (a 0) (color x b ∪ H))
    (w : E → ℝ) :
    ∃ R : Finset (Fin 4),
      (∀ b, Away g (a 0).val (color (x ∘ collapse g v p) b ∪ reopen p H R)) ∧
      ∑ i ∈ R, w (p i) ≤
        (if Sum.inl true ∈ H then max (w (p 2)) (w (p 3)) else 0) +
        (if x (.inl false) = x (.inl true) then min (w (p 1)) (min (w (p 2)) (w (p 3)))
          else 0) := by
  by_cases hp : Sum.inl true ∈ H
  · by_cases hs : x (Sum.inl false) = x (Sum.inl true)
    · by_cases h1 : w (p 1) ≤ min (w (p 2)) (w (p 3))
      · -- The interior edge is a repair, the colors agree, and the arm `p 1` is cheapest.
        obtain ⟨j, hj, hA⟩ := h.extra_repair hl hc
        rcases hj with rfl | rfl
        · refine ⟨{1, 2}, hA, ?_⟩
          rw [if_pos hp, if_pos hs, min_eq_left h1]
          exact (Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)).le.trans
            ((add_comm _ _).le.trans (add_le_add_right (le_max_left _ _) _))
        · refine ⟨{1, 3}, hA, ?_⟩
          rw [if_pos hp, if_pos hs, min_eq_left h1]
          exact (Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)).le.trans
            ((add_comm _ _).le.trans (add_le_add_right (le_max_right _ _) _))
      · -- The interior edge is a repair, the colors agree, and an arm of the edge is cheapest.
        have hlt : min (w (p 2)) (w (p 3)) < w (p 1) := not_le.1 h1
        refine ⟨{2, 3}, h.reconnect (R := {2, 3})
          (fun _ => ⟨Finset.mem_insert_self 2 {3},
            Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)⟩)
          (fun _ => ⟨2, by decide, Or.inr (Finset.mem_insert_self 2 {3})⟩) hc, ?_⟩
        rw [if_pos hp, if_pos hs, min_eq_right hlt.le]
        exact ((Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)).trans
          (max_add_min _ _).symm).le
    · -- The interior edge is a repair and the colors are different.
      obtain ⟨j, hj, hA⟩ := h.one_repair hc hs
      have hjle : w (p j) ≤ max (w (p 2)) (w (p 3)) := by
        rcases hj with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      refine ⟨{j}, hA, ?_⟩
      rw [if_pos hp, if_neg hs]
      exact (Finset.sum_singleton _ _).le.trans (hjle.trans (add_zero _).ge)
  · by_cases hs : x (Sum.inl false) = x (Sum.inl true)
    · -- The interior edge is not a repair and the colors agree: use the cheapest arm.
      obtain ⟨j, hj0, hjw⟩ : ∃ j : Fin 4, j ≠ 0 ∧
          w (p j) = min (w (p 1)) (min (w (p 2)) (w (p 3))) := by
        rcases min_choice (w (p 1)) (min (w (p 2)) (w (p 3))) with k1 | k1
        · exact ⟨1, by decide, k1.symm⟩
        · rcases min_choice (w (p 2)) (w (p 3)) with k2 | k2
          · exact ⟨2, by decide, (k1.trans k2).symm⟩
          · exact ⟨3, by decide, (k1.trans k2).symm⟩
      refine ⟨{j}, h.reconnect (R := {j}) (fun hp' => absurd hp' hp)
        (fun _ => ⟨j, hj0, Or.inr (Finset.mem_singleton_self j)⟩) hc, ?_⟩
      rw [if_neg hp, if_pos hs]
      exact (Finset.sum_singleton _ _).le.trans (hjw.le.trans (zero_add _).ge)
    · -- The interior edge is not a repair and the colors are different: no arm is necessary.
      have e1 : decide ((1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3) = false := by decide
      have e2 : decide ((2 : Fin 4) = 2 ∨ (2 : Fin 4) = 3) = true := by decide
      have ht : ∀ b : Bool, ∃ i : Fin 4, i ≠ 0 ∧
          (x (.inl (decide (i = 2 ∨ i = 3))) = b ∨ i ∈ (∅ : Finset (Fin 4))) := by
        intro b
        by_cases hb : x (Sum.inl false) = b
        · exact ⟨1, by decide,
            Or.inl ((congrArg (fun t : Bool => x (Sum.inl t)) e1).trans hb)⟩
        · exact ⟨2, by decide,
            Or.inl ((congrArg (fun t : Bool => x (Sum.inl t)) e2).trans (bool_third hs hb))⟩
      refine ⟨∅, h.reconnect (R := ∅) (fun hp' => absurd hp' hp) ht hc, ?_⟩
      rw [if_neg hp, if_neg hs]
      exact (Finset.sum_empty.trans (add_zero (0 : ℝ)).symm).le

end

end RailBridge.Paired

/-!
# A larger price allowance

`Affordable w z` compares the larger of the two state charges with the weight of the partner
and the smaller of the two other weights. The old test implies it, and a family of
examples shows that it is strictly weaker.
-/

namespace RailBridge.Paired

/-- The price allowance for the partner `1`. -/
def Affordable (w z : Fin 4 → ℝ) : Prop :=
  max (z 1) (z 0 + 6 * min (w 1) (min (w 2) (w 3))) ≤ w 1 + min (w 2) (w 3)

/-- The old test implies the allowance. The two maxima differ by at most six times the
minimum weight. -/
theorem affordable_of_two_arms (w z : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : 5 * max (z 1) (z 0 + 6 * min (w 1) (min (w 2) (w 3))) + max (z 1) (z 0) ≤ 6 * w 1) :
    Affordable w z := by
  have h1 := le_max_left (z 1) (z 0 + 6 * min (w 1) (min (w 2) (w 3)))
  have h2 := le_max_right (z 1) (z 0 + 6 * min (w 1) (min (w 2) (w 3)))
  have h3 := le_max_left (z 1) (z 0)
  have h4 := le_max_right (z 1) (z 0)
  have h5 : min (w 1) (min (w 2) (w 3)) ≤ min (w 2) (w 3) := min_le_right _ _
  have h6 : 0 ≤ min (w 2) (w 3) := le_min (hw 2) (hw 3)
  unfold Affordable
  exact max_le (by linarith) (by linarith)

/-- For each `t ≥ 5`, the weights `![0, t, 1, 1]` and the prices `![0, t + 1, -(t + 1), 0]`
have the price bound and the allowance, but the test with two repair arms fails for each partner. -/
theorem affordable_strict (t : ℝ) (ht : 5 ≤ t) {w z : Fin 4 → ℝ}
    (hw : w = ![0, t, 1, 1]) (hz : z = ![0, t + 1, -(t + 1), 0]) :
    PriceBound z ∧ Affordable w z ∧ ∀ i : Fin 4, i ≠ 0 →
      6 * w i < 5 * max (z i) (z 0 + 6 * min (w 1) (min (w 2) (w 3))) + max (z i) (z 0) := by
  have w1 : w 1 = t := congrFun hw 1
  have w2 : w 2 = 1 := congrFun hw 2
  have w3 : w 3 = 1 := congrFun hw 3
  have z0 : z 0 = 0 := congrFun hz 0
  have z1 : z 1 = t + 1 := congrFun hz 1
  have z2 : z 2 = -(t + 1) := congrFun hz 2
  have z3 : z 3 = 0 := congrFun hz 3
  have hm : min (w 2) (w 3) = 1 := by rw [w2, w3, min_self]
  have hμ : min (w 1) (min (w 2) (w 3)) = 1 := by
    rw [hm, w1, min_eq_right (show (1 : ℝ) ≤ t by linarith)]
  have key : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 → z 0 + 2 * z k ≤ 0 := by
    intro k h0 h1
    fin_cases k
    · exact absurd rfl h0
    · exact absurd rfl h1
    · show z 0 + 2 * z 2 ≤ 0
      linarith
    · show z 0 + 2 * z 3 ≤ 0
      linarith
  refine ⟨⟨by linarith, fun i j hi hj hij => ?_⟩, ?_, fun i hi => ?_⟩
  · by_cases h : i = 1
    · exact Or.inr (key j hj fun e => hij (h.trans e.symm))
    · exact Or.inl (key i hi h)
  · unfold Affordable
    rw [hμ, hm]
    exact max_le (by linarith) (by linarith)
  · rw [hμ]
    fin_cases i
    · exact absurd rfl hi
    · show 6 * w 1 < 5 * max (z 1) (z 0 + 6 * 1) + max (z 1) (z 0)
      linarith [le_max_left (z 1) (z 0 + 6 * 1), le_max_left (z 1) (z 0)]
    · show 6 * w 2 < 5 * max (z 2) (z 0 + 6 * 1) + max (z 2) (z 0)
      linarith [le_max_right (z 2) (z 0 + 6 * 1), le_max_right (z 2) (z 0)]
    · show 6 * w 3 < 5 * max (z 3) (z 0 + 6 * 1) + max (z 3) (z 0)
      linarith [le_max_right (z 3) (z 0 + 6 * 1), le_max_right (z 3) (z 0)]

end RailBridge.Paired

#print axioms RailBridge.Paired.Arms.repair_charge
#print axioms RailBridge.Paired.affordable_strict
