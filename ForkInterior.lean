import ForkPrices

/-!
# Restore a vertex and pay for the shared repair

First suppose the root is not a neighbor. If the two new edges have equal colors,
one arm attaches the vertex to the other color. For each new edge in the repair,
at most one of its arms suffices. Thus the larger arm price pays for that edge.

The price calculation also covers a neighbor of the root. The edge at the root
has price zero in the smaller graph.
-/

namespace RailBridge.Paired
open Finset

/-- Suppose the cuts in a family are closed under sums modulo two.
If the edge from `i` to `j` makes every cut constant away from the root,
one of the edges from `v` to these ends has the same effect. -/
private theorem cut_choice {V : Type} (X : (V → Bool) → Prop)
    (hX : ∀ f1 f2 : V → Bool, X f1 → X f2 → X (fun z => Bool.xor (f1 z) (f2 z)))
    (i j v u : V) (hi : i ≠ u) (hv : v ≠ u)
    (hij : ∀ f : V → Bool, X f → f i = f j → ∀ s t, s ≠ u → t ≠ u → f s = f t) :
    (∀ f : V → Bool, X f → f i = f v → ∀ s t, s ≠ u → t ≠ u → f s = f t) ∨
      (∀ f : V → Bool, X f → f j = f v → ∀ s t, s ≠ u → t ≠ u → f s = f t) := by
  by_contra hno
  obtain ⟨n1,n2⟩ := not_or.mp hno
  obtain ⟨f1,q1⟩ := not_forall.mp n1
  obtain ⟨x1,q1⟩ := _root_.not_imp.mp q1
  obtain ⟨e1,c1⟩ := _root_.not_imp.mp q1
  obtain ⟨f2,q2⟩ := not_forall.mp n2
  obtain ⟨x2,q2⟩ := _root_.not_imp.mp q2
  obtain ⟨e2,c2⟩ := _root_.not_imp.mp q2
  have d1 : f1 i ≠ f1 j := fun e => c1 (hij f1 x1 e)
  have d2 : f2 i ≠ f2 j := fun e => c2 (hij f2 x2 e)
  have B1 : ∀ s t k l : Bool, s ≠ t → k ≠ l → Bool.xor s k = Bool.xor t l := by decide
  have B2 : ∀ s k l : Bool, k ≠ l → Bool.xor s k ≠ Bool.xor s l := by decide
  have hh : Bool.xor (f1 i) (f2 i) = Bool.xor (f1 v) (f2 v) :=
    hij _ (hX f1 f2 x1 x2) (B1 _ _ _ _ d1 d2) i v hi hv
  rw [← e1,← e2] at hh
  exact B2 _ _ _ d2 hh

/-- One step of the repair. The arms `i0` and `i1` have the same color and are the two arms of
a new edge. If the condition `m` is true, one of the two arms replaces the equality of the
cut at the ends of that edge. -/
private theorem remote_step {V : Type} (ca : Fin 4 → Bool) (pt : Fin 4 → V) (vv uu : V)
    (W : Fin 4 → ℝ) (hW : ∀ i, 0 ≤ W i) (Z : Bool → (V → Bool) → Prop)
    (hZ : ∀ (b : Bool) (f1 f2 : V → Bool), Z b f1 → Z b f2 →
      Z b (fun z => Bool.xor (f1 z) (f2 z)))
    (i0 i1 : Fin 4) (hca : ca i0 = ca i1) (h0 : pt i0 ≠ uu) (hv : vv ≠ uu)
    (R : Finset (Fin 4)) (m : Prop) [Decidable m]
    (hyp : ∀ (b : Bool) (f : V → Bool), Z b f →
      (∀ i, (ca i = b ∨ i ∈ R) → f vv = f (pt i)) →
      ((ca i0 = b ∨ m) → f (pt i0) = f (pt i1)) → ∀ s t, s ≠ uu → t ≠ uu → f s = f t) :
    ∃ R' : Finset (Fin 4),
      ∑ i ∈ R', W i ≤ ∑ i ∈ R, W i + (if m then max (W i0) (W i1) else 0) ∧
      ∀ (b : Bool) (f : V → Bool), Z b f →
        (∀ i, (ca i = b ∨ i ∈ R') → f vv = f (pt i)) →
        ∀ s t, s ≠ uu → t ≠ uu → f s = f t := by
  by_cases hm : m
  · -- Only the color opposite to the color of the two arms can make a new arm necessary.
    obtain ⟨r,hr,key⟩ : ∃ r : Fin 4, W r ≤ max (W i0) (W i1) ∧ ∀ f : V → Bool,
        (Z (!(ca i0)) f ∧ ∀ i, (ca i = (!(ca i0)) ∨ i ∈ R) → f vv = f (pt i)) →
        f (pt r) = f vv → ∀ s t, s ≠ uu → t ≠ uu → f s = f t := by
      rcases cut_choice
        (fun f => Z (!(ca i0)) f ∧ ∀ i, (ca i = (!(ca i0)) ∨ i ∈ R) → f vv = f (pt i))
        (fun f1 f2 k1 k2 => ⟨hZ _ f1 f2 k1.1 k2.1,
          fun i hi => congrArg₂ Bool.xor (k1.2 i hi) (k2.2 i hi)⟩)
        (pt i0) (pt i1) vv uu h0 hv (fun f k e => hyp _ f k.1 k.2 fun _ => e) with k|k
      · exact ⟨i0,le_max_left _ _,k⟩
      · exact ⟨i1,le_max_right _ _,k⟩
    have B : ∀ c b : Bool, c ≠ b → b = !c := by decide
    refine ⟨insert r R,?_,?_⟩
    · rw [if_pos hm]
      by_cases hrR : r ∈ R
      · rw [insert_eq_of_mem hrR]
        linarith [hW i0,le_max_left (W i0) (W i1)]
      · rw [sum_insert hrR]
        linarith
    · intro b f hz hatt
      by_cases hb : ca i0 = b
      · exact hyp b f hz (fun i hi => hatt i (hi.imp_right fun hh => mem_insert_of_mem hh))
          (fun _ => (hatt i0 (Or.inl hb)).symm.trans (hatt i1 (Or.inl (hca.symm.trans hb))))
      · have hb' : b = !(ca i0) := B _ _ hb
        subst hb'
        exact key f ⟨hz,fun i hi => hatt i (hi.imp_right fun hh => mem_insert_of_mem hh)⟩
          (hatt r (Or.inr (mem_insert_self r R))).symm
  · refine ⟨R,le_of_eq (by rw [if_neg hm,add_zero]),
      fun b f hz hatt => hyp b f hz hatt fun hor => ?_⟩
    rcases hor with hb|hmm
    · exact (hatt i0 (Or.inl hb)).symm.trans (hatt i1 (Or.inl (hca.symm.trans hb)))
    · exact (hm hmm).elim

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- A repair of the smaller graph gives a repair of the initial graph when the root is not an
end of an arm. The arm set costs at most the price of the arm `p j`, if the two new edges have
the same color, plus the larger arm price of each new edge that is in the repair set. -/
theorem Arms.remote_repair (h : Arms g v p a) (u : Rest v)
    (hn : ∀ i, a i ≠ u) {x : Smaller g v → Bool} {H : Finset (Smaller g v)}
    (hc : ∀ b, Away (smooth g a) u (color x b ∪ H))
    (w : E → ℝ) (hw : ∀ d, 0 ≤ w d) (j : Fin 4) :
    ∃ R : Finset (Fin 4),
      (∀ b, Away g u.val (color (x ∘ collapse g v p) b ∪ reopen p H R)) ∧
      ∑ i ∈ R, w (p i) ≤ (if x (.inl false) = x (.inl true) then w (p j) else 0) +
        (if Sum.inl false ∈ H then max (w (p 0)) (w (p 1)) else 0) +
        (if Sum.inl true ∈ H then max (w (p 2)) (w (p 3)) else 0) := by
  have hvu : v ≠ u.val := fun he => u.property he.symm
  have hau : ∀ i, (a i).val ≠ u.val := fun i he => hn i (Subtype.ext he)
  -- The color of each arm in the lifted coloring.
  obtain ⟨ca,hca⟩ : ∃ ca : Fin 4 → Bool, ∀ i, ca i = x (.inl (decide (i = 2 ∨ i = 3))) :=
    ⟨fun i => x (.inl (decide (i = 2 ∨ i = 3))),fun _ => rfl⟩
  have e0 : decide ((0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3) = false := by decide
  have e1 : decide ((1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3) = false := by decide
  have e2 : decide ((2 : Fin 4) = 2 ∨ (2 : Fin 4) = 3) = true := by decide
  have e3 : decide ((3 : Fin 4) = 2 ∨ (3 : Fin 4) = 3) = true := by decide
  have c0 : ca 0 = x (.inl false) := (hca 0).trans (congrArg (fun t : Bool => x (Sum.inl t)) e0)
  have c1 : ca 1 = x (.inl false) := (hca 1).trans (congrArg (fun t : Bool => x (Sum.inl t)) e1)
  have c2 : ca 2 = x (.inl true) := (hca 2).trans (congrArg (fun t : Bool => x (Sum.inl t)) e2)
  have c3 : ca 3 = x (.inl true) := (hca 3).trans (congrArg (fun t : Bool => x (Sum.inl t)) e3)
  have B3 : ∀ s t b : Bool, s ≠ t → s ≠ b → t = b := by decide
  -- The first arm set attaches `v` to each color.
  obtain ⟨R0,hR0c,hR0⟩ : ∃ R0 : Finset (Fin 4),
      ∑ i ∈ R0, w (p i) ≤ (if x (.inl false) = x (.inl true) then w (p j) else 0) ∧
      ∀ b : Bool, ∃ i, ca i = b ∨ i ∈ R0 := by
    by_cases hmono : x (.inl false) = x (.inl true)
    · exact ⟨{j},le_of_eq ((sum_singleton _ _).trans (if_pos hmono).symm),
        fun _ => ⟨j,Or.inr (mem_singleton_self j)⟩⟩
    · refine ⟨∅,le_of_eq (sum_empty.trans (if_neg hmono).symm),fun b => ?_⟩
      by_cases hb : x (.inl false) = b
      · exact ⟨0,Or.inl (c0.trans hb)⟩
      · exact ⟨2,Or.inl (c2.trans (B3 _ _ _ hmono hb))⟩
  -- The cuts that respect the kept edges of one color and of the repair set.
  obtain ⟨Y,hY⟩ : ∃ Y : Bool → (V → Bool) → Prop, ∀ b f, Y b f ↔ ∀ d : Keep g v,
      Sum.inr d ∈ color x b ∪ H → (g d.val).1 ≠ u.val → (g d.val).2 ≠ u.val →
        f (g d.val).1 = f (g d.val).2 :=
    ⟨fun b f => ∀ d : Keep g v,
      Sum.inr d ∈ color x b ∪ H → (g d.val).1 ≠ u.val → (g d.val).2 ≠ u.val →
        f (g d.val).1 = f (g d.val).2,fun _ _ => Iff.rfl⟩
  have hYx : ∀ (b : Bool) (f1 f2 : V → Bool), Y b f1 → Y b f2 →
      Y b (fun z => Bool.xor (f1 z) (f2 z)) := fun b f1 f2 k1 k2 =>
    (hY b _).mpr fun d hd n1 n2 =>
      congrArg₂ Bool.xor ((hY b f1).mp k1 d hd n1 n2) ((hY b f2).mp k2 d hd n1 n2)
  -- With the two equalities of the new edges, the smaller graph makes each cut constant.
  have base : ∀ (b : Bool) (f : V → Bool),
      (Y b f ∧ ((ca 2 = b ∨ Sum.inl true ∈ H) → f (a 2).val = f (a 3).val)) →
      (∀ i, (ca i = b ∨ i ∈ R0) → f v = f (a i).val) →
      ((ca 0 = b ∨ Sum.inl false ∈ H) → f (a 0).val = f (a 1).val) →
      ∀ s t, s ≠ u.val → t ≠ u.val → f s = f t := by
    rintro b f ⟨hy,h23⟩ hatt h01
    have hrest : ∀ s t : Rest v, s ≠ u → t ≠ u → f s.val = f t.val := by
      apply hc b (fun s => f s.val)
      rintro (c|d) hd
      · intro _ _
        cases c
        · have hm : x (.inl false) = b ∨ Sum.inl false ∈ H := by simpa [color] using hd
          exact h01 (hm.imp_left fun e => c0.trans e)
        · have hm : x (.inl true) = b ∨ Sum.inl true ∈ H := by simpa [color] using hd
          exact h23 (hm.imp_left fun e => c2.trans e)
      · intro n1 n2
        exact (hY b f).mp hy d hd (fun he => n1 (Subtype.ext he)) (fun he => n2 (Subtype.ext he))
    obtain ⟨i,hi⟩ := hR0 b
    have hvi : f v = f (a i).val := hatt i hi
    have hall : ∀ s : V, s ≠ u.val → f s = f (a i).val := by
      intro s hs
      by_cases hsv : s = v
      · rw [hsv]
        exact hvi
      · exact hrest ⟨s,hsv⟩ (a i) (fun he => hs (congrArg Subtype.val he)) (hn i)
    exact fun s t hs ht => (hall s hs).trans (hall t ht).symm
  -- Replace the first new edge, then the second new edge.
  obtain ⟨R1,hR1c,hR1⟩ := remote_step ca (fun i => (a i).val) v u.val (fun i => w (p i))
    (fun i => hw (p i))
    (fun b f => Y b f ∧ ((ca 2 = b ∨ Sum.inl true ∈ H) → f (a 2).val = f (a 3).val))
    (fun b f1 f2 k1 k2 => ⟨hYx b f1 f2 k1.1 k2.1,
      fun hh => congrArg₂ Bool.xor (k1.2 hh) (k2.2 hh)⟩)
    0 1 (c0.trans c1.symm) (hau 0) hvu R0 (Sum.inl false ∈ H) base
  obtain ⟨R2,hR2c,hR2⟩ := remote_step ca (fun i => (a i).val) v u.val (fun i => w (p i))
    (fun i => hw (p i)) Y hYx 2 3 (c2.trans c3.symm) (hau 2) hvu R1 (Sum.inl true ∈ H)
    (fun b f hy hatt h23 => hR1 b f ⟨hy,h23⟩ hatt)
  refine ⟨R2,?_,hR2c.trans (add_le_add_right (hR1c.trans (add_le_add_right hR0c _)) _)⟩
  intro b f hf
  refine hR2 b f ((hY b f).mpr ?_) ?_
  · intro d hd n1 n2
    apply hf d.val _ n1 n2
    rcases mem_union.mp hd with hd|hd
    · exact mem_union_left _ (by simpa only [color,mem_filter,Function.comp_apply,
        collapse_keep,mem_univ] using hd)
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
        ⟨mem_univ d,hd⟩)))
  · intro i hi
    have hpi : p i ∈ color (x ∘ collapse g v p) b ∪ reopen p H R2 := by
      rcases hi with he|he
      · have he' : x (.inl (decide (i = 2 ∨ i = 3))) = b := (hca i).symm.trans he
        exact mem_union_left _ (by simpa only [color,mem_filter,mem_univ,true_and,
          Function.comp_apply,h.at_arm] using he')
      · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ he))
    have hh := hf (p i) hpi
    rcases h.ends i with he|he <;> rw [he] at hh
    · exact hh hvu (hau i)
    · exact (hh (hau i) hvu).symm

#print axioms Arms.remote_repair

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

def jointPrice (w : E → ℝ) (d f : ℝ) : Smaller g v → ℝ
  | .inl false => d
  | .inl true => f
  | .inr e => w e.val

def firstPrice (a : Fin 4 → Rest v) (u : Rest v) (w : Fin 4 → ℝ) : ℝ :=
  if a 0 = u then 0 else max (w 0) (w 1)

def spare (a : Fin 4 → Rest v) (u : Rest v) (w : Fin 4 → ℝ) : ℝ :=
  (if a 0 = u then w 0 + w 1 else min (w 0) (w 1)) + min (w 2) (w 3)

def leastArm (a : Fin 4 → Rest v) (u : Rest v) (w : Fin 4 → ℝ) : ℝ :=
  if a 0 = u then min (w 1) (min (w 2) (w 3))
  else min (min (w 0) (w 1)) (min (w 2) (w 3))

def jointCost (g : E → V × V) {v : V} (a : Fin 4 → Rest v) (u : Rest v)
    (w : E → ℝ) (p : Fin 4 → E) : Smaller g v → ℝ :=
  jointPrice w (firstPrice a u (w ∘ p)) (max (w (p 2)) (w (p 3)))

/-- The payment identity with a price on each of the two new edges. The row cost of the
restored graph is the row cost of the smaller graph, plus the repairs on the arms, minus the
arm prices, with a correction for each new edge. -/
theorem Arms.jointPayment (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (w : E → ℝ) (q₀ q₁ : ℝ) (H : Finset (Smaller g v)) (R : Finset (Fin 4)) :
    6 * (∑ e ∈ reopen p H R, w e) - ∑ e, w e =
    6 * (∑ e ∈ H, jointPrice w q₀ q₁ e) - ∑ e : Smaller g v, jointPrice w q₀ q₁ e +
      6 * (∑ i ∈ R, w (p i)) - ∑ i, w (p i) + q₀ + q₁ -
      (if Sum.inl false ∈ H then 6 * q₀ else 0) -
      (if Sum.inl true ∈ H then 6 * q₁ else 0) := by
  have hd : Disjoint (R.image p)
      ((univ.filter fun d : Keep g v => Sum.inr d ∈ H).image Subtype.val) := by
    rw [disjoint_left]
    intro e h1 h2
    obtain ⟨i,_,rfl⟩ := mem_image.mp h1
    obtain ⟨d,_,he⟩ := mem_image.mp h2
    have hm := congrArg (collapse g v p) he
    simp only [collapse_keep,h.at_arm,reduceCtorEq] at hm
  have he : ∑ e ∈ H, jointPrice w q₀ q₁ e =
      ∑ e : Smaller g v, if e ∈ H then jointPrice w q₀ q₁ e else 0 := by
    rw [← sum_filter]
    simp
  rw [reopen,sum_union hd,sum_image h.distinct.injOn,sum_image Subtype.val_injective.injOn,
    sum_filter,h.sum hl w,he,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_bool,Fintype.sum_bool]
  simp only [jointPrice]
  split_ifs <;> ring

/-- Two times the least arm price is at most the spare price. -/
theorem spare_min {a : Fin 4 → Rest v} {u : Rest v} {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    2 * leastArm a u w ≤ spare a u w := by
  unfold leastArm spare
  split_ifs
  · linarith [min_le_left (w 1) (min (w 2) (w 3)), min_le_right (w 1) (min (w 2) (w 3)),
      hw 0]
  · linarith [min_le_left (min (w 0) (w 1)) (min (w 2) (w 3)),
      min_le_right (min (w 0) (w 1)) (min (w 2) (w 3))]

omit [Fintype E] [DecidableEq E] in
/-- The prices of the smaller graph are not negative. -/
theorem joint_nonneg (a : Fin 4 → Rest v) (u : Rest v) (p : Fin 4 → E) {w : E → ℝ}
    (hw : ∀ d, 0 ≤ w d) : ∀ e, 0 ≤ jointCost g a u w p e := by
  rintro (c | e)
  · cases c
    · show 0 ≤ if a 0 = u then (0 : ℝ) else max (w (p 0)) (w (p 1))
      split_ifs
      · exact le_rfl
      · exact (hw (p 0)).trans (le_max_left _ _)
    · show 0 ≤ max (w (p 2)) (w (p 3))
      exact (hw (p 2)).trans (le_max_left _ _)
  · exact hw e.val

/-- A row of the smaller graph gives a row of the restored graph. Each new edge has the
larger price of its two arms, or the price 0 for the pair at `u`. The row cost increases by
at most six times the least arm price when the two new edges have the same color, minus the
spare price. The vertex `u` is not adjacent to `v`, or it is the neighbor on arm 0. -/
theorem Arms.jointRow (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0)
    {x : Smaller g v → Bool} {H : Finset (Smaller g v)}
    (hc : ∀ b, Away (smooth g a) u (color x b ∪ H))
    (w : E → ℝ) (hw : ∀ d, 0 ≤ w d) :
    ∃ R : Finset (Fin 4),
      (∀ b, Away g u.val (color (x ∘ collapse g v p) b ∪ reopen p H R)) ∧
      6 * (∑ d ∈ reopen p H R, w d) - ∑ d, w d ≤
        6 * (∑ d ∈ H, jointCost g a u w p d) - (∑ d, jointCost g a u w p d) -
        spare a u (w ∘ p) +
          (if x (.inl false) = x (.inl true) then 6 * leastArm a u (w ∘ p) else 0) := by
  have hpay : ∀ R : Finset (Fin 4), 6 * (∑ d ∈ reopen p H R, w d) - ∑ d, w d =
      6 * (∑ d ∈ H, jointCost g a u w p d) - (∑ d, jointCost g a u w p d) +
        6 * (∑ i ∈ R, w (p i)) - ∑ i, w (p i) + firstPrice a u (w ∘ p) +
        max (w (p 2)) (w (p 3)) -
        (if Sum.inl false ∈ H then 6 * firstPrice a u (w ∘ p) else 0) -
        (if Sum.inl true ∈ H then 6 * max (w (p 2)) (w (p 3)) else 0) :=
    h.jointPayment hl w (firstPrice a u (w ∘ p)) (max (w (p 2)) (w (p 3))) H
  rw [Fin.sum_univ_four] at hpay
  have h23 := min_add_max (w (p 2)) (w (p 3))
  by_cases h0 : a 0 = u
  · -- The vertex `u` is the neighbor on arm 0. The pair of arms 0 and 1 has no price.
    have hc' : ∀ b, Away (smooth g a) (a 0) (color x b ∪ H) := by
      rw [h0]
      exact hc
    obtain ⟨R, hR, hcost⟩ := h.repair_charge hl hc' w
    have hF : firstPrice a u (w ∘ p) = 0 := by simp only [firstPrice, if_pos h0]
    have hS : spare a u (w ∘ p) = w (p 0) + w (p 1) + min (w (p 2)) (w (p 3)) := by
      simp only [spare, if_pos h0, Function.comp_apply]
    have hL : leastArm a u (w ∘ p) = min (w (p 1)) (min (w (p 2)) (w (p 3))) := by
      simp only [leastArm, if_pos h0, Function.comp_apply]
    refine ⟨R, by rw [← h0]; exact hR, ?_⟩
    have hpR := hpay R
    split_ifs at hcost hpR ⊢ <;> linarith
  · -- The vertex `u` is not adjacent to `v`. Arm `j` has the least price of the four arms.
    have hn : ∀ i, a i ≠ u := by
      intro i hi
      have hi0 := hu i hi
      subst hi0
      exact h0 hi
    obtain ⟨j, hj⟩ : ∃ j : Fin 4,
        w (p j) ≤ min (min (w (p 0)) (w (p 1))) (min (w (p 2)) (w (p 3))) := by
      rcases min_choice (min (w (p 0)) (w (p 1))) (min (w (p 2)) (w (p 3))) with e | e
      · rcases min_choice (w (p 0)) (w (p 1)) with e' | e'
        · exact ⟨0, (e.trans e').ge⟩
        · exact ⟨1, (e.trans e').ge⟩
      · rcases min_choice (w (p 2)) (w (p 3)) with e' | e'
        · exact ⟨2, (e.trans e').ge⟩
        · exact ⟨3, (e.trans e').ge⟩
    obtain ⟨R, hR, hcost⟩ := h.remote_repair u hn hc w hw j
    have hF : firstPrice a u (w ∘ p) = max (w (p 0)) (w (p 1)) := by
      simp only [firstPrice, if_neg h0, Function.comp_apply]
    have hS : spare a u (w ∘ p) = min (w (p 0)) (w (p 1)) + min (w (p 2)) (w (p 3)) := by
      simp only [spare, if_neg h0, Function.comp_apply]
    have hL : leastArm a u (w ∘ p) =
        min (min (w (p 0)) (w (p 1))) (min (w (p 2)) (w (p 3))) := by
      simp only [leastArm, if_neg h0, Function.comp_apply]
    refine ⟨R, hR, ?_⟩
    have hpR := hpay R
    have h01 := min_add_max (w (p 0)) (w (p 1))
    split_ifs at hcost hpR ⊢ <;> linarith

end

#print axioms Arms.jointRow

/-!
# The connection through the restored vertex can remove a repair

Separate the two interior ends by a cut of the smaller graph after root deletion.
Keep each edge of the specified color and each repair below the threshold within one side.
Choose such a cut with the minimum number of repair edges across it.
After restoration, one repair edge across this cut is redundant.
-/

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- The two ends connect away from the root through the color and all edges of price below `t`. -/
def LinkedBelow (g : E → V × V) (u i j : V) (x : E → Bool) (b : Bool)
    (w : E → ℝ) (t : ℝ) : Prop :=
  ∀ f : V → Bool, (∀ e, x e = b ∨ w e < t →
    (g e).1 ≠ u → (g e).2 ≠ u → f (g e).1 = f (g e).2) → f i = f j

theorem release_edge (g : E → V × V) (u i j : V) (hi : i ≠ u) (hj : j ≠ u)
    (x : E → Bool) (b : Bool) (H : Finset E) (hc : Away g u (color x b ∪ H))
    (w : E → ℝ) (t : ℝ) (hbad : ¬ LinkedBelow g u i j x b w t) :
    ∃ e ∈ H, x e ≠ b ∧ t ≤ w e ∧ ∀ f : V → Bool,
      (∀ d ∈ color x b ∪ H.erase e,
        (g d).1 ≠ u → (g d).2 ≠ u → f (g d).1 = f (g d).2) →
      f i = f j → f (g e).1 = f (g e).2 := by
  -- The repair edges away from the root that a cut separates.
  obtain ⟨X,hX⟩ : ∃ X : (V → Bool) → Finset E, ∀ f e,
      e ∈ X f ↔ e ∈ H ∧ (g e).1 ≠ u ∧ (g e).2 ≠ u ∧ f (g e).1 ≠ f (g e).2 :=
    ⟨fun f => H.filter fun e => (g e).1 ≠ u ∧ (g e).2 ≠ u ∧ f (g e).1 ≠ f (g e).2,
      fun f e => Finset.mem_filter⟩
  -- The threshold cut separates the two vertices.
  obtain ⟨f0,hf0,hne0⟩ : ∃ f : V → Bool,
      (∀ e, x e = b ∨ w e < t →
        (g e).1 ≠ u → (g e).2 ≠ u → f (g e).1 = f (g e).2) ∧ f i ≠ f j := by
    by_contra hcon
    exact hbad fun f hf => Classical.byContradiction fun hne => hcon ⟨f,hf,hne⟩
  -- A cut that agrees with the color and with the cheap repairs has a crossing count.
  have hex : ∃ n : ℕ, ∃ f : V → Bool, f i ≠ f j ∧
      (∀ e, x e = b → (g e).1 ≠ u → (g e).2 ≠ u → f (g e).1 = f (g e).2) ∧
      (∀ e ∈ H, w e < t → (g e).1 ≠ u → (g e).2 ≠ u → f (g e).1 = f (g e).2) ∧
      (X f).card = n :=
    ⟨_,f0,hne0,fun e he => hf0 e (Or.inl he),fun e _ he => hf0 e (Or.inr he),rfl⟩
  classical
  -- Take such a cut with the least crossing count.
  obtain ⟨f,hfne,hfb,hfH,hfn⟩ := Nat.find_spec hex
  -- Some repair edge crosses it, because the color with the repairs connects.
  obtain ⟨e,he⟩ : (X f).Nonempty := by
    by_contra hemp
    refine hfne (hc f (fun d hd h1 h2 => ?_) i j hi hj)
    rcases Finset.mem_union.mp hd with hd | hd
    · exact hfb d (Finset.mem_filter.mp hd).2 h1 h2
    · exact Classical.byContradiction fun hne => hemp ⟨d,(hX f d).mpr ⟨hd,h1,h2,hne⟩⟩
  obtain ⟨heH,he1,he2,hecross⟩ := (hX f e).mp he
  have hxb : x e ≠ b := fun hxe => hecross (hfb e hxe he1 he2)
  have htw : t ≤ w e := not_lt.mp fun hlt => hecross (hfH e heH hlt he1 he2)
  refine ⟨e,heH,hxb,htw,?_⟩
  intro d hd hdij
  by_contra hde
  -- The sum of the two cuts crosses fewer repair edges.
  obtain ⟨f',hf'⟩ : ∃ f' : V → Bool, ∀ q, f' q = Bool.xor (f q) (d q) :=
    ⟨fun q => Bool.xor (f q) (d q),fun _ => rfl⟩
  have h1 : f' i ≠ f' j := by
    rw [hf',hf']
    exact (by decide : ∀ a b c d : Bool, a ≠ b → c = d → Bool.xor a c ≠ Bool.xor b d)
      _ _ _ _ hfne hdij
  have h2 : ∀ k, x k = b → (g k).1 ≠ u → (g k).2 ≠ u → f' (g k).1 = f' (g k).2 := by
    intro k hk k1 k2
    have hkc : k ∈ color x b := Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩
    rw [hf',hf']
    exact (by decide : ∀ a b c d : Bool, a = b → c = d → Bool.xor a c = Bool.xor b d)
      _ _ _ _ (hfb k hk k1 k2) (hd k (Finset.mem_union_left _ hkc) k1 k2)
  have h3 : ∀ k ∈ H, w k < t → (g k).1 ≠ u → (g k).2 ≠ u → f' (g k).1 = f' (g k).2 := by
    intro k hkH hlt k1 k2
    have hke : k ≠ e := by
      intro hke
      rw [hke] at hlt
      exact absurd hlt (not_lt.mpr htw)
    rw [hf',hf']
    exact (by decide : ∀ a b c d : Bool, a = b → c = d → Bool.xor a c = Bool.xor b d)
      _ _ _ _ (hfH k hkH hlt k1 k2)
      (hd k (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hke,hkH⟩)) k1 k2)
  have hsub : X f' ⊆ (X f).erase e := by
    intro k hk
    obtain ⟨hkH,k1,k2,kc⟩ := (hX f' k).mp hk
    rw [hf',hf'] at kc
    have hke : k ≠ e := by
      intro hke
      rw [hke] at kc
      exact kc ((by decide : ∀ a b c d : Bool, a ≠ b → c ≠ d → Bool.xor a c = Bool.xor b d)
        _ _ _ _ hecross hde)
    have hdk := hd k (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hke,hkH⟩)) k1 k2
    exact Finset.mem_erase.mpr ⟨hke,(hX f k).mpr ⟨hkH,k1,k2,
      (by decide : ∀ a b c d : Bool, Bool.xor a c ≠ Bool.xor b d → c = d → a ≠ b)
        _ _ _ _ kc hdk⟩⟩
  have hlt : (X f').card < (X f).card :=
    (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem he)
  have hmin : Nat.find hex ≤ (X f').card := Nat.find_min' hex ⟨f',h1,h2,h3,rfl⟩
  omega

#print axioms release_edge

/-- For equal colors, restoration connects arms one and two. If these ends were separate,
remove one repair edge of price `t` or more. -/
theorem Arms.refund (h : Arms g v p a)
    (u : Rest v) (hu : ∀ i, a i = u → i = 0)
    {x : Smaller g v → Bool} {H : Finset (Smaller g v)}
    {R : Finset (Fin 4)} (hc : ∀ b, Away (smooth g a) u (color x b ∪ H))
    (hy : ∀ b, Away g u.val (color (x ∘ collapse g v p) b ∪ reopen p H R))
    (w : E → ℝ) (t : ℝ) (heq : x (.inl false) = x (.inl true))
    (hsep : ¬ LinkedBelow (smooth g a) u (a 1) (a 2) x (x (.inl false)) (jointCost g a u w p) t) :
    ∃ K : Finset E, (∀ b, Away g u.val (color (x ∘ collapse g v p) b ∪ K)) ∧
      (∑ d ∈ K, w d) + t ≤ ∑ d ∈ reopen p H R, w d := by
  have hne : ∀ i : Fin 4, i ≠ 0 → a i ≠ u := fun i hi hiu => hi (hu i hiu)
  have hall : ∀ c : Bool, x (.inl c) = x (.inl false) := by
    intro c
    cases c
    · rfl
    · exact heq.symm
  have key : ∀ r q s : Bool, s ≠ r → s ≠ q → q = r := by decide
  obtain ⟨e, heH, hxe, hte, hprop⟩ := release_edge (smooth g a) u (a 1) (a 2)
    (hne 1 (by decide)) (hne 2 (by decide)) x (x (.inl false)) H (hc _)
    (jointCost g a u w p) t hsep
  -- The released edge is not a new edge, because the two new edges have the color `b`.
  rcases e with c | d
  · exact absurd (hall c) hxe
  have hdm : d.val ∈ reopen p H R :=
    mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ d, heH⟩))
  have hw : t ≤ w d.val := hte
  have hs := sum_erase_add (reopen p H R) w hdm
  refine ⟨(reopen p H R).erase d.val, ?_, by linarith⟩
  intro b' f hf
  have hvu : v ≠ u.val := Ne.symm u.property
  apply hy b' f
  intro e' he' h1 h2
  by_cases hed : e' = d.val
  swap
  · refine hf e' ?_ h1 h2
    rcases mem_union.mp he' with hm | hm
    · exact mem_union_left _ hm
    · exact mem_union_right _ (mem_erase.mpr ⟨hed, hm⟩)
  subst hed
  by_cases hxb : x (.inr d) = b'
  · -- The released edge has the color `b'`, thus it stays in the row.
    refine hf d.val (mem_union_left _ ?_) h1 h2
    simpa only [color,mem_filter,mem_univ,true_and,Function.comp_apply,collapse_keep]
      using hxb
  -- The color `b'` is the color of the two new edges. The cut `f` goes to the smaller graph.
  have hb := key (x (.inl false)) b' (x (.inr d)) hxe hxb
  subst hb
  have harm : ∀ i, a i ≠ u → f v = f (a i).val := by
    intro i hiu
    have hp : p i ∈ color (x ∘ collapse g v p) (x (.inl false)) ∪
        (reopen p H R).erase d.val :=
      mem_union_left _ (by simpa only [color,mem_filter,mem_univ,true_and,
        Function.comp_apply,h.at_arm] using hall (decide (i = 2 ∨ i = 3)))
    have hh := hf (p i) hp
    have hn : (a i).val ≠ u.val := fun he => hiu (Subtype.ext he)
    rcases h.ends i with hi | hi <;> rw [hi] at hh
    · exact hh hvu hn
    · exact (hh hn hvu).symm
  refine hprop (fun z => f z.val) ?_
    ((harm 1 (hne 1 (by decide))).symm.trans (harm 2 (hne 2 (by decide))))
  rintro (c | k) hk h1' h2'
  · cases c
    · exact (harm 0 h1').symm.trans (harm 1 h2')
    · exact (harm 2 h1').symm.trans (harm 3 h2')
  · refine hf k.val ?_ (fun he => h1' (Subtype.ext he)) (fun he => h2' (Subtype.ext he))
    rcases mem_union.mp hk with hk | hk
    · exact mem_union_left _ (by simpa only [color,mem_filter,Function.comp_apply,
        collapse_keep,mem_univ] using hk)
    · obtain ⟨hkd, hkH⟩ := mem_erase.mp hk
      exact mem_union_right _ (mem_erase.mpr
        ⟨fun he => hkd (congrArg Sum.inr (Subtype.ext he)),
          mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ k, hkH⟩))⟩)

end

#print axioms Arms.refund

end RailBridge.Paired
