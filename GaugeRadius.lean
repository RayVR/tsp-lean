import GaugePaths
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat

namespace GaugeRadius

section AffineWeights

variable {V : Type*}

/-- On each gauge edge, the weight with tolerance `r` equals the base weight plus `r`. -/
theorem gaugeWeight_eq_zero_add {α : Type*} [AddGroup α] (c : V → V → α) (r : α)
    {u v : V × Bool} (h : GaugePaths.gaugeAdj u v) :
    GaugePaths.gaugeWeight c r u v = GaugePaths.gaugeWeight c 0 u v + r := by
  rcases u with ⟨a, ba⟩
  rcases v with ⟨b, bb⟩
  rcases h with ⟨_, hba⟩
  cases ba <;> cases bb
  · exact False.elim (hba rfl)
  · simp [GaugePaths.gaugeWeight]
  · simp [GaugePaths.gaugeWeight]
  · exact False.elim (hba rfl)

/-- The weight of a gauge walk at tolerance `r` equals its base weight plus length times `r`. -/
theorem walk_weight_gaugeWeight {α : Type*} [CommRing α] (c : V → V → α) (r : α)
    {u v : V × Bool} (p : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v) :
    p.weight (GaugePaths.gaugeWeight c r) =
      p.weight (GaugePaths.gaugeWeight c 0) + (p.length : α) * r := by
  induction p with
  | nil _ =>
    simp [PotentialPaths.Walk.weight, PotentialPaths.Walk.length]
  | @cons a b d h q ih =>
    rw [PotentialPaths.Walk.weight, PotentialPaths.Walk.weight, PotentialPaths.Walk.length,
      gaugeWeight_eq_zero_add c r h, ih]
    push_cast
    ring

/-- The real weight of a gauge walk for rational `c` and real `r` equals its base weight plus length times `r`. -/
theorem walk_weight_gaugeWeight_real (c : V → V → ℚ) (r : ℝ)
    {u v : V × Bool} (p : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v) :
    p.weight (GaugePaths.gaugeWeight (fun i j => (c i j : ℝ)) r) =
      ((p.weight (GaugePaths.gaugeWeight c 0) : ℚ) : ℝ) + (p.length : ℝ) * r := by
  rw [walk_weight_gaugeWeight (fun i j => (c i j : ℝ)) r p]
  have hfun :
      GaugePaths.gaugeWeight (fun i j => (c i j : ℝ)) (0 : ℝ) =
        fun a b => ((GaugePaths.gaugeWeight c 0 a b : ℚ) : ℝ) := by
    funext a b
    simpa using GaugePaths.gaugeWeight_cast_real c 0 a b
  rw [hfun, GaugePaths.walk_weight_cast_real]

end AffineWeights

section FoldHelpers

private theorem init_le_fold_max {ι α : Type*} [DecidableEq ι] [LinearOrder α]
    (s : Finset ι) (b : α) (f : ι → α) :
    b ≤ Finset.fold max b f s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

private theorem mem_le_fold_max {ι α : Type*} [DecidableEq ι] [LinearOrder α]
    (s : Finset ι) (b : α) (f : ι → α) {u : ι} (hu : u ∈ s) :
    f u ≤ Finset.fold max b f s := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_mem_empty u hu)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hu with rfl | hus
    · exact le_max_left _ _
    · exact le_trans (ih hus) (le_max_right _ _)

private theorem fold_max_le {ι α : Type*} [DecidableEq ι] [LinearOrder α]
    (s : Finset ι) (b : α) (f : ι → α) {x : α}
    (hb : b ≤ x) (hf : ∀ u ∈ s, f u ≤ x) :
    Finset.fold max b f s ≤ x := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih (fun u hu => hf u (Finset.mem_insert_of_mem hu)))

private theorem fold_max_eq_init_or_exists_mem {ι α : Type*} [DecidableEq ι] [LinearOrder α]
    (s : Finset ι) (b : α) (f : ι → α) :
    Finset.fold max b f s = b ∨ ∃ u ∈ s, Finset.fold max b f s = f u := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases le_total (f a) (Finset.fold max b f s) with hle | hge
    · rw [max_eq_right hle]
      rcases ih with hbase | ⟨u, hu, heq⟩
      · exact Or.inl hbase
      · exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, heq⟩
    · rw [max_eq_left hge]
      exact Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩

private theorem foldl_min_if_le_init {α : Type*} (P : α → Prop) [DecidablePred P]
    (f : α → WithTop ℚ) (l : List α) (init : WithTop ℚ) :
    l.foldl (fun acc x => if P x then min acc (f x) else acc) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    by_cases hy : P y
    · simp only [hy, ↓reduceIte]
      exact le_trans (ih _) (min_le_left _ _)
    · simp only [hy, ↓reduceIte]
      exact ih init

private theorem foldl_min_if_le_mem {α : Type*} (P : α → Prop) [DecidablePred P]
    (f : α → WithTop ℚ) (l : List α) (init : WithTop ℚ) {x : α} (hx : x ∈ l) (hPx : P x) :
    l.foldl (fun acc y => if P y then min acc (f y) else acc) init ≤ f x := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hxs
    · simp only [hPx, ↓reduceIte]
      exact le_trans (foldl_min_if_le_init P f ys _) (min_le_right _ _)
    · exact ih _ hxs

private theorem le_foldl_min_if {α : Type*} (P : α → Prop) [DecidablePred P]
    (f : α → WithTop ℚ) (l : List α) (init a : WithTop ℚ)
    (hinit : a ≤ init) (hf : ∀ x ∈ l, P x → a ≤ f x) :
    a ≤ l.foldl (fun acc x => if P x then min acc (f x) else acc) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
    simp only [List.foldl_cons]
    by_cases hy : P y
    · simp only [hy, ↓reduceIte]
      exact ih (min init (f y)) (le_min hinit (hf y (List.mem_cons_self ..) hy))
        (fun x hx hPx => hf x (List.mem_cons_of_mem _ hx) hPx)
    · simp only [hy, ↓reduceIte]
      exact ih init hinit (fun x hx hPx => hf x (List.mem_cons_of_mem _ hx) hPx)

private theorem init_le_foldl_max {α : Type*} (g : α → ℚ) (l : List α) (init : ℚ) :
    init ≤ l.foldl (fun acc x => max acc (g x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih _)

private theorem mem_le_foldl_max {α : Type*} (g : α → ℚ) (l : List α) (init : ℚ)
    {x : α} (hx : x ∈ l) :
    g x ≤ l.foldl (fun acc y => max acc (g y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact le_trans (le_max_right _ _) (init_le_foldl_max g ys _)
    · exact ih _ hxs

private theorem foldl_max_le {α : Type*} (g : α → ℚ) (l : List α) (init bound : ℚ)
    (hinit : init ≤ bound) (hg : ∀ x ∈ l, g x ≤ bound) :
    l.foldl (fun acc x => max acc (g x)) init ≤ bound := by
  induction l generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih (max init (g y)) (max_le hinit (hg y (List.mem_cons_self ..)))
      (fun x hx => hg x (List.mem_cons_of_mem _ hx))

end FoldHelpers

section MinPlusDP

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The finite set of vertices that receive an edge from `u`. -/
def outNeighbors (adj : U → U → Prop) [DecidableRel adj] (u : U) : Finset U :=
  Finset.univ.filter (fun x => adj u x)

/-- Calculate one layer of the min-plus DP from the previous layer. -/
def dpLayerStep (adj : U → U → Prop) [DecidableRel adj] (w : U → U → ℚ)
    (prev : U → U → WithTop ℚ) (u v : U) : WithTop ℚ :=
  (outNeighbors adj u).inf (fun x => (w u x : WithTop ℚ) + prev x v)

/-- Calculate the minimum walk weight of length `k` from `u` to `v`. -/
def dpLayer (adj : U → U → Prop) [DecidableRel adj] (w : U → U → ℚ) :
    ℕ → U → U → WithTop ℚ
  | 0 => fun u v => if u = v then (0 : WithTop ℚ) else ⊤
  | k + 1 => dpLayerStep adj w (dpLayer adj w k)

/-- Each DP entry is at most the weight of each walk of that length. -/
theorem dpLayer_le_walk_weight (adj : U → U → Prop) [DecidableRel adj] (w : U → U → ℚ)
    {u v : U} (p : PotentialPaths.Walk adj u v) :
    dpLayer adj w p.length u v ≤ ((p.weight w : ℚ) : WithTop ℚ) := by
  induction p with
  | nil x =>
    simp [dpLayer, PotentialPaths.Walk.length, PotentialPaths.Walk.weight]
  | @cons a b d h q ih =>
    have hb : b ∈ outNeighbors adj a := by
      simp [outNeighbors, h]
    calc
      dpLayer adj w (PotentialPaths.Walk.cons h q).length a d
          = (outNeighbors adj a).inf (fun x => (w a x : WithTop ℚ) + dpLayer adj w q.length x d) := rfl
      _ ≤ (w a b : WithTop ℚ) + dpLayer adj w q.length b d := Finset.inf_le hb
      _ ≤ (w a b : WithTop ℚ) + ((q.weight w : ℚ) : WithTop ℚ) := add_le_add_left ih _
      _ = (((PotentialPaths.Walk.cons h q).weight w : ℚ) : WithTop ℚ) := by
        simp [PotentialPaths.Walk.weight, WithTop.coe_add]

/-- Each finite DP entry equals the weight of a walk of length `k`. -/
theorem dpLayer_exists_walk (adj : U → U → Prop) [DecidableRel adj] (w : U → U → ℚ) :
    ∀ (k : ℕ) (u v : U) (wt : ℚ),
      dpLayer adj w k u v = (wt : WithTop ℚ) →
      ∃ p : PotentialPaths.Walk adj u v, p.length = k ∧ p.weight w = wt
  | 0, u, v, wt, h => by
    by_cases huv : u = v
    · subst huv
      simp only [dpLayer, ↓reduceIte] at h
      have hwt : (0 : ℚ) = wt := WithTop.coe_eq_coe.mp h
      subst hwt
      exact ⟨.nil u, rfl, rfl⟩
    · simp only [dpLayer, huv, ↓reduceIte] at h
      exact False.elim (WithTop.top_ne_coe h)
  | k + 1, u, v, wt, h => by
    have hne_top : dpLayer adj w (k + 1) u v ≠ ⊤ := by
      rw [h]
      exact WithTop.coe_ne_top
    have hnonempty : (outNeighbors adj u).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have htop : dpLayer adj w (k + 1) u v = ⊤ := by
        simp [dpLayer, dpLayerStep, hempty]
      exact hne_top htop
    obtain ⟨x, hx, hmin⟩ :=
      Finset.exists_mem_eq_inf (outNeighbors adj u) hnonempty
        (fun y => (w u y : WithTop ℚ) + dpLayer adj w k y v)
    have hux : adj u x := (Finset.mem_filter.mp hx).2
    have hstep : (wt : WithTop ℚ) = (w u x : WithTop ℚ) + dpLayer adj w k x v :=
      h.symm.trans hmin
    cases hsub : dpLayer adj w k x v with
    | top =>
      rw [hsub, WithTop.add_top] at hstep
      exact False.elim (WithTop.coe_ne_top hstep)
    | coe wt' =>
      rw [hsub] at hstep
      have hsum : wt = w u x + wt' := by
        have hcoe : (wt : WithTop ℚ) = ((w u x + wt' : ℚ) : WithTop ℚ) := by
          simpa [WithTop.coe_add] using hstep
        exact WithTop.coe_eq_coe.mp hcoe
      rcases dpLayer_exists_walk adj w k x v wt' hsub with ⟨q, hlen, hqwt⟩
      refine ⟨.cons hux q, ?_, ?_⟩
      · simp [PotentialPaths.Walk.length, hlen]
      · simp [PotentialPaths.Walk.weight, hqwt, hsum]

/-- Calculate a nonnegative radius bound from a length and a DP entry. -/
def entryRatio (k : ℕ) : WithTop ℚ → ℚ
  | none => 0
  | some wt => max 0 (-wt / (k : ℚ))

theorem entryRatio_nonneg (k : ℕ) (entry : WithTop ℚ) : 0 ≤ entryRatio k entry := by
  cases entry with
  | top => exact le_rfl
  | coe wt => exact le_max_left _ _

theorem ratio_le_entryRatio {k : ℕ} (hk : 1 ≤ k) {entry : WithTop ℚ} {wt : ℚ}
    (hle : entry ≤ (wt : WithTop ℚ)) :
    -wt / (k : ℚ) ≤ entryRatio k entry := by
  cases entry with
  | top =>
    exact False.elim (not_lt_of_ge hle (WithTop.coe_lt_top wt))
  | coe m =>
    have hm : m ≤ wt := WithTop.coe_le_coe.mp hle
    have hkpos : (0 : ℚ) < (k : ℚ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
    have hdiv : -wt / (k : ℚ) ≤ -m / (k : ℚ) :=
      div_le_div_of_nonneg_right (neg_le_neg hm) (le_of_lt hkpos)
    exact le_trans hdiv (le_max_right _ _)

end MinPlusDP

section OptimalRadius

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Calculate the optimal radius from the bounded DP layers. -/
def optimalRadius (c : V → V → ℚ) : ℚ :=
  Finset.fold max (0 : ℚ)
    (fun kv : ℕ × (V × Bool) =>
      entryRatio kv.1
        (dpLayer (GaugePaths.gaugeAdj (V := V)) (GaugePaths.gaugeWeight c 0) kv.1 kv.2 kv.2))
    (Finset.Icc 1 (2 * Fintype.card V) ×ˢ (Finset.univ : Finset (V × Bool)))

/-- The optimal radius is nonnegative. -/
theorem optimalRadius_nonneg (c : V → V → ℚ) : 0 ≤ optimalRadius c :=
  init_le_fold_max _ _ _

/-- Each bounded diagonal entry gives a lower bound for the optimal radius. -/
theorem entryRatio_le_optimalRadius (c : V → V → ℚ) {k : ℕ} {v : V × Bool}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * Fintype.card V) :
    entryRatio k
      (dpLayer (GaugePaths.gaugeAdj (V := V)) (GaugePaths.gaugeWeight c 0) k v v) ≤
      optimalRadius c := by
  have hmem :
      (k, v) ∈
        Finset.Icc 1 (2 * Fintype.card V) ×ˢ (Finset.univ : Finset (V × Bool)) :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, Finset.mem_univ v⟩
  exact mem_le_fold_max
    (Finset.Icc 1 (2 * Fintype.card V) ×ˢ (Finset.univ : Finset (V × Bool)))
    (0 : ℚ)
    (fun kv : ℕ × (V × Bool) =>
      entryRatio kv.1
        (dpLayer (GaugePaths.gaugeAdj (V := V)) (GaugePaths.gaugeWeight c 0) kv.1 kv.2 kv.2))
    hmem

/-- Each nonempty closed walk of bounded length gives a lower bound for the optimal radius. -/
theorem walk_ratio_le_optimalRadius (c : V → V → ℚ) {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hpos : 1 ≤ w.length) (hlen : w.length ≤ 2 * Fintype.card V) :
    -w.weight (GaugePaths.gaugeWeight c 0) / (w.length : ℚ) ≤ optimalRadius c := by
  have hdp :
      dpLayer (GaugePaths.gaugeAdj (V := V)) (GaugePaths.gaugeWeight c 0) w.length v v ≤
        ((w.weight (GaugePaths.gaugeWeight c 0) : ℚ) : WithTop ℚ) :=
    dpLayer_le_walk_weight (GaugePaths.gaugeAdj (V := V)) (GaugePaths.gaugeWeight c 0) w
  exact le_trans (ratio_le_entryRatio hpos hdp) (entryRatio_le_optimalRadius c hpos hlen)

/-- The optimal radius is the maximum of zero and the values `-weight(w0) / length` for short nonempty closed walks. -/
theorem optimalRadius_le_iff (c : V → V → ℚ) (r : ℚ) :
    optimalRadius c ≤ r ↔
      0 ≤ r ∧
      ∀ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
        1 ≤ w.length → w.length ≤ 2 * Fintype.card V →
        -w.weight (GaugePaths.gaugeWeight c 0) / (w.length : ℚ) ≤ r := by
  constructor
  · intro hr
    refine ⟨le_trans (optimalRadius_nonneg c) hr, ?_⟩
    intro v w hpos hlen
    exact le_trans (walk_ratio_le_optimalRadius c w hpos hlen) hr
  · rintro ⟨hr0, hall⟩
    apply fold_max_le _ _ _ hr0
    intro kv hkv
    rcases Finset.mem_product.mp hkv with ⟨hk, _⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    cases hdp :
        dpLayer (GaugePaths.gaugeAdj (V := V)) (GaugePaths.gaugeWeight c 0) kv.1 kv.2 kv.2 with
    | top =>
      simpa [entryRatio] using hr0
    | coe wt =>
      rcases dpLayer_exists_walk (GaugePaths.gaugeAdj (V := V)) (GaugePaths.gaugeWeight c 0)
          kv.1 kv.2 kv.2 wt hdp with ⟨w, hwlen, hwwt⟩
      have hbound := hall kv.2 w (hwlen.symm ▸ hk1) (hwlen.symm ▸ hk2)
      rw [hwlen, hwwt] at hbound
      exact max_le hr0 hbound

/-- Each short nonempty closed walk has nonnegative weight for `r ≥ optimalRadius c`. -/
theorem closed_walk_weight_nonneg_of_optimalRadius_le {c : V → V → ℚ} {r : ℚ}
    (hr : optimalRadius c ≤ r) {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hpos : 1 ≤ w.length) (hlen : w.length ≤ 2 * Fintype.card V) :
    0 ≤ w.weight (GaugePaths.gaugeWeight c r) := by
  have hratio : -w.weight (GaugePaths.gaugeWeight c 0) / (w.length : ℚ) ≤ r :=
    le_trans (walk_ratio_le_optimalRadius c w hpos hlen) hr
  have hkpos : (0 : ℚ) < (w.length : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hpos
  have hmul : -w.weight (GaugePaths.gaugeWeight c 0) ≤ r * (w.length : ℚ) :=
    (div_le_iff₀ hkpos).mp hratio
  rw [walk_weight_gaugeWeight]
  linarith

/-- If the optimal radius is positive, a nonempty closed walk of bounded length has zero weight at that radius. -/
theorem exists_zero_weight_closed_walk_of_pos {c : V → V → ℚ}
    (hpos : 0 < optimalRadius c) :
    ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      1 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧
      w.weight (GaugePaths.gaugeWeight c (optimalRadius c)) = 0 := by
  rcases fold_max_eq_init_or_exists_mem
      (Finset.Icc 1 (2 * Fintype.card V) ×ˢ (Finset.univ : Finset (V × Bool)))
      (0 : ℚ)
      (fun kv : ℕ × (V × Bool) =>
        entryRatio kv.1
          (dpLayer (GaugePaths.gaugeAdj (V := V)) (GaugePaths.gaugeWeight c 0) kv.1 kv.2 kv.2)) with
    hzero | ⟨⟨k, v⟩, hkv, heq⟩
  · exact False.elim (ne_of_gt hpos hzero)
  · rcases Finset.mem_product.mp hkv with ⟨hk, _⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    cases hdp :
        dpLayer (GaugePaths.gaugeAdj (V := V)) (GaugePaths.gaugeWeight c 0) k v v with
    | top =>
      have h0 : optimalRadius c = 0 := by
        simpa [entryRatio, hdp] using heq
      exact False.elim (ne_of_gt hpos h0)
    | coe wt =>
      have hmax : max (0 : ℚ) (-wt / (k : ℚ)) = optimalRadius c := by
        simpa [entryRatio, hdp] using heq.symm
      have hratio : -wt / (k : ℚ) = optimalRadius c := by
        rcases le_total (0 : ℚ) (-wt / (k : ℚ)) with hge | hle
        · rwa [max_eq_right hge] at hmax
        · rw [max_eq_left hle] at hmax
          exact False.elim (ne_of_gt hpos hmax.symm)
      rcases dpLayer_exists_walk (GaugePaths.gaugeAdj (V := V)) (GaugePaths.gaugeWeight c 0)
          k v v wt hdp with ⟨w, hwlen, hwwt⟩
      refine ⟨v, w, hwlen.symm ▸ hk1, hwlen.symm ▸ hk2, ?_⟩
      have hkne : (k : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
      rw [walk_weight_gaugeWeight, hwlen, hwwt, ← hratio, mul_div_cancel₀ (-wt) hkne]
      ring

/-- The rational solver returns `some p` for `r ≥ optimalRadius c`. -/
theorem solve_some_of_optimalRadius_le {c : V → V → ℚ} {r : ℚ}
    (hr : optimalRadius c ≤ r) :
    ∃ p : V → ℚ, GaugePaths.solve c r = some p := by
  cases hsolve : GaugePaths.solve c r with
  | some p => exact ⟨p, rfl⟩
  | none =>
    exfalso
    rcases GaugePaths.solve_none_implies_negative_walk hsolve with ⟨v, w, hpos, hlen, hneg⟩
    exact not_lt_of_ge (closed_walk_weight_nonneg_of_optimalRadius_le hr w hpos hlen) hneg

/-- For symmetric rational data, a rational vertex potential reaches the optimal radius. -/
theorem optimalRadius_attained_rat {c : V → V → ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i) :
    ∃ p : V → ℚ, GaugePaths.solve c (optimalRadius c) = some p ∧
      ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ optimalRadius c := by
  rcases solve_some_of_optimalRadius_le (c := c) le_rfl with ⟨p, hsolve⟩
  exact ⟨p, hsolve, GaugePaths.solve_sound hc hsolve⟩

/-- Each feasible nonnegative real radius satisfies `r ≥ optimalRadius c`. -/
theorem optimalRadius_le_of_exists_real_of_nonneg {c : V → V → ℚ} {r : ℝ}
    (hr0 : 0 ≤ r)
    (hex : ∃ p : V → ℝ, ∀ i j : V, i ≠ j → |(c i j : ℝ) - p i - p j| ≤ r) :
    (optimalRadius c : ℝ) ≤ r := by
  rcases eq_or_lt_of_le (optimalRadius_nonneg c) with hzero | hpos
  · rw [← hzero]
    simpa using hr0
  · rcases hex with ⟨p, hp⟩
    rcases exists_zero_weight_closed_walk_of_pos hpos with ⟨v, w, hwpos, _, hzero⟩
    have hfeas :
        PotentialPaths.Feasible (GaugePaths.gaugeAdj (V := V))
          (GaugePaths.gaugeWeight (fun i j => (c i j : ℝ)) r) :=
      ⟨GaugePaths.liftPotential p, GaugePaths.isPotential_liftPotential hp⟩
    have hnonneg :
        0 ≤ w.weight (GaugePaths.gaugeWeight (fun i j => (c i j : ℝ)) r) :=
      PotentialPaths.closed_walk_weight_nonneg_of_feasible hfeas w
    rw [walk_weight_gaugeWeight_real] at hnonneg
    have hqeq :
        w.weight (GaugePaths.gaugeWeight c 0) + (w.length : ℚ) * optimalRadius c = 0 := by
      rw [walk_weight_gaugeWeight] at hzero
      exact hzero
    have hreq :
        ((w.weight (GaugePaths.gaugeWeight c 0) : ℚ) : ℝ) +
          (w.length : ℝ) * (optimalRadius c : ℝ) = 0 := by
      exact_mod_cast hqeq
    have hlenpos : (0 : ℝ) < (w.length : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hwpos
    nlinarith

/-- On a nontrivial vertex set each feasible real radius satisfies `r ≥ optimalRadius c`. -/
theorem optimalRadius_le_of_exists_real [Nontrivial V] {c : V → V → ℚ} {r : ℝ}
    (hex : ∃ p : V → ℝ, ∀ i j : V, i ≠ j → |(c i j : ℝ) - p i - p j| ≤ r) :
    (optimalRadius c : ℝ) ≤ r := by
  rcases hex with ⟨p, hp⟩
  rcases exists_pair_ne V with ⟨i, j, hij⟩
  have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (hp i j hij)
  exact optimalRadius_le_of_exists_real_of_nonneg hr0 ⟨p, hp⟩

/-- No real vertex potential exists at a nonnegative real radius less than `optimalRadius c`. -/
theorem not_exists_real_lt_optimalRadius_of_nonneg {c : V → V → ℚ} {r : ℝ}
    (hr0 : 0 ≤ r) (hlt : r < (optimalRadius c : ℝ)) :
    ¬ ∃ p : V → ℝ, ∀ i j : V, i ≠ j → |(c i j : ℝ) - p i - p j| ≤ r := by
  intro hex
  exact not_lt_of_ge (optimalRadius_le_of_exists_real_of_nonneg hr0 hex) hlt

/-- On a nontrivial vertex set, no real vertex potential exists at a real radius less than `optimalRadius c`. -/
theorem not_exists_real_lt_optimalRadius [Nontrivial V] {c : V → V → ℚ} {r : ℝ}
    (hlt : r < (optimalRadius c : ℝ)) :
    ¬ ∃ p : V → ℝ, ∀ i j : V, i ≠ j → |(c i j : ℝ) - p i - p j| ≤ r := by
  intro hex
  exact not_lt_of_ge (optimalRadius_le_of_exists_real hex) hlt

/-- For symmetric rational data and nonnegative rational `r`, a rational potential exists if and only if `optimalRadius c ≤ r`. -/
theorem exists_rat_iff_optimalRadius_le {c : V → V → ℚ} {r : ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i) (hr0 : 0 ≤ r) :
    (∃ p : V → ℚ, ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ r) ↔ optimalRadius c ≤ r := by
  constructor
  · rintro ⟨p, hp⟩
    have hreal : ∃ q : V → ℝ, ∀ i j : V, i ≠ j → |(c i j : ℝ) - q i - q j| ≤ (r : ℝ) := by
      refine ⟨fun i => (p i : ℝ), ?_⟩
      intro i j hij
      dsimp only
      exact_mod_cast hp i j hij
    have hle : (optimalRadius c : ℝ) ≤ (r : ℝ) :=
      optimalRadius_le_of_exists_real_of_nonneg (by exact_mod_cast hr0) hreal
    exact_mod_cast hle
  · intro hr
    rcases solve_some_of_optimalRadius_le hr with ⟨p, hsolve⟩
    exact ⟨p, GaugePaths.solve_sound hc hsolve⟩

/-- For symmetric rational data and nonnegative real `r`, a real potential exists if and only if `optimalRadius c ≤ r`. -/
theorem exists_real_iff_optimalRadius_le {c : V → V → ℚ} {r : ℝ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i) (hr0 : 0 ≤ r) :
    (∃ p : V → ℝ, ∀ i j : V, i ≠ j → |(c i j : ℝ) - p i - p j| ≤ r) ↔
      (optimalRadius c : ℝ) ≤ r := by
  constructor
  · exact optimalRadius_le_of_exists_real_of_nonneg hr0
  · intro hr
    rcases optimalRadius_attained_rat hc with ⟨p, _, hp⟩
    refine ⟨fun i => (p i : ℝ), ?_⟩
    intro i j hij
    have hq : |(c i j : ℝ) - (p i : ℝ) - (p j : ℝ)| ≤ (optimalRadius c : ℝ) := by
      exact_mod_cast hp i j hij
    exact le_trans hq hr

/-- On a nontrivial vertex set, a real potential exists for symmetric rational data if and only if `optimalRadius c ≤ r`. -/
theorem exists_real_iff_optimalRadius_le_of_nontrivial [Nontrivial V] {c : V → V → ℚ} {r : ℝ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i) :
    (∃ p : V → ℝ, ∀ i j : V, i ≠ j → |(c i j : ℝ) - p i - p j| ≤ r) ↔
      (optimalRadius c : ℝ) ≤ r := by
  constructor
  · exact optimalRadius_le_of_exists_real
  · intro hr
    have hr0 : 0 ≤ r := le_trans (by exact_mod_cast optimalRadius_nonneg c) hr
    exact (exists_real_iff_optimalRadius_le hc hr0).mpr hr

end OptimalRadius

section MaterializedTables

/-- Finite table for one walk length of the DP. -/
abbrev LayerTable (m : ℕ) := Vector (Vector (WithTop ℚ) m) m

/-- Make the length-zero table with `0` on the diagonal and `⊤` off the diagonal. -/
def initLayerTable (m : ℕ) : LayerTable m :=
  Vector.ofFn fun u => Vector.ofFn fun v => if u = v then (0 : WithTop ℚ) else ⊤

/-- Make the next layer table from the previous layer table. -/
def stepLayerTable {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (w : Fin m → Fin m → ℚ) (prev : LayerTable m) : LayerTable m :=
  Vector.ofFn fun u =>
    Vector.ofFn fun v =>
      (List.finRange m).foldl
        (fun acc x =>
          if adj u x then
            min acc ((w u x : WithTop ℚ) + prev[x][v])
          else
            acc)
        (⊤ : WithTop ℚ)

/-- Reference table at exact length `k`. -/
def layerTableAt {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (w : Fin m → Fin m → ℚ) : ℕ → LayerTable m
  | 0 => initLayerTable m
  | k + 1 => stepLayerTable adj w (layerTableAt adj w k)

/-- Make layer tables in sequence in one forward pass. -/
def buildLayersAux {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (w : Fin m → Fin m → ℚ) : ℕ → ℕ → LayerTable m → List (ℕ × LayerTable m)
  | 0, _, _ => []
  | steps + 1, k, prev =>
    let cur := stepLayerTable adj w prev
    (k + 1, cur) :: buildLayersAux adj w steps (k + 1) cur

/-- Make all layer tables for lengths `1` to `maxLen`. -/
def buildLayers {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (w : Fin m → Fin m → ℚ) (maxLen : ℕ) : List (ℕ × LayerTable m) :=
  buildLayersAux adj w maxLen 0 (initLayerTable m)

/-- Calculate the maximum diagonal ratio from one layer table. -/
def layerDiagRadius {m : ℕ} (k : ℕ) (tbl : LayerTable m) : ℚ :=
  (List.finRange m).foldl (fun acc v => max acc (entryRatio k tbl[v][v])) 0

/-- Calculate the maximum diagonal ratio from a list of layer tables. -/
def optimalRadiusFromLayers {m : ℕ} (layers : List (ℕ × LayerTable m)) : ℚ :=
  layers.foldl (fun acc kv => max acc (layerDiagRadius kv.1 kv.2)) 0

/-- Computable bijection between `Fin n × Bool` and `Fin (2 * n)`. -/
def gaugeEquiv (n : ℕ) : Fin n × Bool ≃ Fin (2 * n) where
  toFun
    | (i, false) => ⟨i.val, by omega⟩
    | (i, true) => ⟨i.val + n, by omega⟩
  invFun k :=
    if h : k.val < n then
      (⟨k.val, h⟩, false)
    else
      (⟨k.val - n, by omega⟩, true)
  left_inv := by
    rintro ⟨i, b⟩
    cases b with
    | false =>
      have hi : i.val < n := i.isLt
      simp [hi]
    | true =>
      have hnot : ¬ i.val + n < n := by omega
      simp [hnot]
  right_inv := by
    intro k
    by_cases hk : k.val < n
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      ext
      dsimp only
      omega

/-- Gauge adjacency indexed by `Fin (2 * n)`. -/
abbrev gaugeAdjFin (n : ℕ) (u v : Fin (2 * n)) : Prop :=
  GaugePaths.gaugeAdj ((gaugeEquiv n).symm u) ((gaugeEquiv n).symm v)

/-- Base gauge weight indexed by `Fin (2 * n)`. -/
abbrev gaugeWeight0Fin {n : ℕ} (c : Fin n → Fin n → ℚ) (u v : Fin (2 * n)) : ℚ :=
  GaugePaths.gaugeWeight c 0 ((gaugeEquiv n).symm u) ((gaugeEquiv n).symm v)

/-- Run the layer-table DP to calculate the optimal radius. -/
def optimalRadiusExec {n : ℕ} (c : Fin n → Fin n → ℚ) : ℚ :=
  optimalRadiusFromLayers (buildLayers (gaugeAdjFin n) (gaugeWeight0Fin c) (2 * n))

private theorem vector_ofFn_get {α : Type*} {m : ℕ} (f : Fin m → α) (i : Fin m) :
    (Vector.ofFn f)[i] = f i := by
  simp

theorem stepLayerTable_get_eq_dpLayerStep
    {U : Type*} [Fintype U] [DecidableEq U] {m : ℕ}
    (e : U ≃ Fin m) (adj : U → U → Prop) [DecidableRel adj] (w : U → U → ℚ)
    (prevT : LayerTable m) (prevF : U → U → WithTop ℚ)
    (hprev : ∀ a b : Fin m, prevT[a][b] = prevF (e.symm a) (e.symm b))
    (u v : Fin m) :
    (stepLayerTable (fun a b => adj (e.symm a) (e.symm b))
      (fun a b => w (e.symm a) (e.symm b)) prevT)[u][v] =
      dpLayerStep adj w prevF (e.symm u) (e.symm v) := by
  simp only [stepLayerTable, vector_ofFn_get, dpLayerStep]
  apply le_antisymm
  · apply Finset.le_inf
    intro y hy
    have huy : adj (e.symm u) y := (Finset.mem_filter.mp hy).2
    have hux : adj (e.symm u) (e.symm (e y)) := by simpa using huy
    have hle :=
      foldl_min_if_le_mem (fun x : Fin m => adj (e.symm u) (e.symm x))
        (fun x : Fin m => (w (e.symm u) (e.symm x) : WithTop ℚ) + prevT[x][v])
        (List.finRange m) (⊤ : WithTop ℚ) (List.mem_finRange (e y)) hux
    dsimp only at hle
    rw [hprev (e y) v, Equiv.symm_apply_apply] at hle
    exact hle
  · apply le_foldl_min_if
    · exact le_top
    · intro x _ hux
      have hmem : e.symm x ∈ outNeighbors adj (e.symm u) := by
        simp [outNeighbors, hux]
      rw [hprev x v]
      exact Finset.inf_le (f := fun y => (w (e.symm u) y : WithTop ℚ) + prevF y (e.symm v)) hmem

theorem layerTableAt_get_eq_dpLayer
    {U : Type*} [Fintype U] [DecidableEq U] {m : ℕ}
    (e : U ≃ Fin m) (adj : U → U → Prop) [DecidableRel adj] (w : U → U → ℚ) :
    ∀ (k : ℕ) (u v : Fin m),
      (layerTableAt (fun a b => adj (e.symm a) (e.symm b))
        (fun a b => w (e.symm a) (e.symm b)) k)[u][v] =
        dpLayer adj w k (e.symm u) (e.symm v)
  | 0, u, v => by
    simp only [layerTableAt, initLayerTable, vector_ofFn_get, dpLayer]
    by_cases huv : u = v
    · subst huv
      simp
    · have hne : e.symm u ≠ e.symm v := fun h => huv (e.symm.injective h)
      simp [huv, hne]
  | k + 1, u, v => by
    exact stepLayerTable_get_eq_dpLayerStep e adj w
      (layerTableAt (fun a b => adj (e.symm a) (e.symm b))
        (fun a b => w (e.symm a) (e.symm b)) k)
      (dpLayer adj w k)
      (layerTableAt_get_eq_dpLayer e adj w k) u v

private theorem mem_buildLayersAux {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (w : Fin m → Fin m → ℚ) :
    ∀ (steps k : ℕ) (kv : ℕ × LayerTable m),
      kv ∈ buildLayersAux adj w steps k (layerTableAt adj w k) →
      k + 1 ≤ kv.1 ∧ kv.1 ≤ k + steps ∧ kv.2 = layerTableAt adj w kv.1
  | 0, _, _, h => by cases h
  | steps + 1, k, kv, h => by
    simp only [buildLayersAux, List.mem_cons] at h
    rcases h with rfl | htail
    · exact ⟨le_rfl, by omega, rfl⟩
    · have hrec := mem_buildLayersAux adj w steps (k + 1) kv htail
      exact ⟨by omega, by omega, hrec.2.2⟩

private theorem layerTableAt_mem_buildLayersAux {m : ℕ} (adj : Fin m → Fin m → Prop)
    [DecidableRel adj] (w : Fin m → Fin m → ℚ) :
    ∀ (steps k j : ℕ), k + 1 ≤ j → j ≤ k + steps →
      (j, layerTableAt adj w j) ∈ buildLayersAux adj w steps k (layerTableAt adj w k)
  | 0, _, _, h1, h2 => by omega
  | steps + 1, k, j, h1, h2 => by
    simp only [buildLayersAux, List.mem_cons]
    by_cases hj : j = k + 1
    · subst hj
      exact Or.inl rfl
    · right
      exact layerTableAt_mem_buildLayersAux adj w steps (k + 1) j (by omega) (by omega)

private theorem entryRatio_le_layerDiagRadius {m : ℕ} (k : ℕ) (tbl : LayerTable m) (v : Fin m) :
    entryRatio k tbl[v][v] ≤ layerDiagRadius k tbl :=
  mem_le_foldl_max (fun u : Fin m => entryRatio k tbl[u][u])
    (List.finRange m) 0 (List.mem_finRange v)

private theorem layerDiagRadius_le_optimalRadiusFromLayers {m : ℕ}
    (layers : List (ℕ × LayerTable m)) {k : ℕ} {tbl : LayerTable m} (h : (k, tbl) ∈ layers) :
    layerDiagRadius k tbl ≤ optimalRadiusFromLayers layers := by
  have h1 := mem_le_foldl_max (fun p : ℕ × LayerTable m => layerDiagRadius p.1 p.2) layers 0 h
  exact h1

/-- The layer-table DP gives the same value as `optimalRadius`. -/
theorem optimalRadiusExec_eq_optimalRadius {n : ℕ} (c : Fin n → Fin n → ℚ) :
    optimalRadiusExec c = optimalRadius c := by
  have hcard : 2 * Fintype.card (Fin n) = 2 * n := by
    simp
  have hlayerEq :
      ∀ (k : ℕ) (u v : Fin (2 * n)),
        (layerTableAt (gaugeAdjFin n) (gaugeWeight0Fin c) k)[u][v] =
          dpLayer (GaugePaths.gaugeAdj (V := Fin n)) (GaugePaths.gaugeWeight c 0) k
            ((gaugeEquiv n).symm u) ((gaugeEquiv n).symm v) := by
    intro k u v
    exact layerTableAt_get_eq_dpLayer (gaugeEquiv n)
      (GaugePaths.gaugeAdj (V := Fin n)) (GaugePaths.gaugeWeight c 0) k u v
  apply le_antisymm
  · unfold optimalRadiusExec optimalRadiusFromLayers
    apply foldl_max_le _ _ _ (optimalRadius c) (optimalRadius_nonneg c)
    intro kv hkv
    have hmem := mem_buildLayersAux (gaugeAdjFin n) (gaugeWeight0Fin c) (2 * n) 0 kv hkv
    rcases hmem with ⟨hk1, hk2, htbl⟩
    unfold layerDiagRadius
    apply foldl_max_le _ _ _ (optimalRadius c) (optimalRadius_nonneg c)
    intro v _
    rw [htbl, hlayerEq kv.1 v v]
    exact entryRatio_le_optimalRadius c hk1 (by omega)
  · unfold optimalRadius
    have hnonneg : 0 ≤ optimalRadiusExec c := by
      unfold optimalRadiusExec optimalRadiusFromLayers
      exact init_le_foldl_max _ _ _
    apply fold_max_le _ _ _ hnonneg
    intro kv hkv
    rcases Finset.mem_product.mp hkv with ⟨hk, _⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    have hlayer :
        (kv.1, layerTableAt (gaugeAdjFin n) (gaugeWeight0Fin c) kv.1) ∈
          buildLayers (gaugeAdjFin n) (gaugeWeight0Fin c) (2 * n) :=
      layerTableAt_mem_buildLayersAux (gaugeAdjFin n) (gaugeWeight0Fin c) (2 * n) 0 kv.1 hk1
        (by omega)
    have hdiag :=
      entryRatio_le_layerDiagRadius kv.1
        (layerTableAt (gaugeAdjFin n) (gaugeWeight0Fin c) kv.1) (gaugeEquiv n kv.2)
    have houter :
        layerDiagRadius kv.1 (layerTableAt (gaugeAdjFin n) (gaugeWeight0Fin c) kv.1) ≤
          optimalRadiusExec c :=
      layerDiagRadius_le_optimalRadiusFromLayers _ hlayer
    have hget :
        (layerTableAt (gaugeAdjFin n) (gaugeWeight0Fin c) kv.1)[gaugeEquiv n kv.2][gaugeEquiv n kv.2] =
          dpLayer (GaugePaths.gaugeAdj (V := Fin n)) (GaugePaths.gaugeWeight c 0) kv.1 kv.2 kv.2 := by
      rw [hlayerEq kv.1 (gaugeEquiv n kv.2) (gaugeEquiv n kv.2), Equiv.symm_apply_apply]
    rw [hget] at hdiag
    exact le_trans hdiag houter

end MaterializedTables

section Examples

-- The layer-table DP returns `0` for `GaugePaths.ex3Data`.
#guard optimalRadiusExec GaugePaths.ex3Data == (0 : ℚ)

-- The layer-table DP returns `1 / 2` for `GaugePaths.ex4Matching`.
#guard optimalRadiusExec GaugePaths.ex4Matching == (1 / 2 : ℚ)

/-- The base weight of `GaugePaths.ex4NegativeWalk` for `GaugePaths.ex4Matching` is `-2`. -/
theorem ex4Matching_walk_base_weight :
    GaugePaths.ex4NegativeWalk.length = 4 ∧
    GaugePaths.ex4NegativeWalk.weight (GaugePaths.gaugeWeight GaugePaths.ex4Matching 0) = -2 := by
  constructor
  · rfl
  · simp only [GaugePaths.ex4NegativeWalk, PotentialPaths.Walk.weight, GaugePaths.gaugeWeight,
      GaugePaths.ex4Matching]
    norm_num

/-- The optimal radius for `GaugePaths.ex4Matching` is `1 / 2`. -/
theorem example_ex4Matching_optimalRadius :
    optimalRadius GaugePaths.ex4Matching = 1 / 2 := by
  apply le_antisymm
  · have hex :
        ∃ p : Fin 4 → ℚ, ∀ i j : Fin 4, i ≠ j → |GaugePaths.ex4Matching i j - p i - p j| ≤ 1 / 2 := by
      refine ⟨fun _ => 1 / 4, ?_⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [GaugePaths.ex4Matching, abs_le] <;> norm_num
    exact (exists_rat_iff_optimalRadius_le GaugePaths.ex4Matching_symm (by norm_num)).mp hex
  · have hbound :=
      walk_ratio_le_optimalRadius GaugePaths.ex4Matching GaugePaths.ex4NegativeWalk
        (by rw [ex4Matching_walk_base_weight.1]; decide)
        (by rw [ex4Matching_walk_base_weight.1]; decide)
    rw [ex4Matching_walk_base_weight.1, ex4Matching_walk_base_weight.2] at hbound
    norm_num at hbound
    exact hbound

/-- The layer-table DP returns `1 / 2` for `GaugePaths.ex4Matching`. -/
theorem example_ex4Matching_exec :
    optimalRadiusExec GaugePaths.ex4Matching = 1 / 2 := by
  rw [optimalRadiusExec_eq_optimalRadius, example_ex4Matching_optimalRadius]

/-- At the optimal radius `1 / 2`, `GaugePaths.ex4NegativeWalk` has zero adjusted weight. -/
theorem example_ex4Matching_tight_walk :
    GaugePaths.ex4NegativeWalk.length = 4 ∧
    GaugePaths.ex4NegativeWalk.weight
      (GaugePaths.gaugeWeight GaugePaths.ex4Matching (optimalRadius GaugePaths.ex4Matching)) = 0 := by
  refine ⟨ex4Matching_walk_base_weight.1, ?_⟩
  rw [example_ex4Matching_optimalRadius, walk_weight_gaugeWeight,
    ex4Matching_walk_base_weight.1, ex4Matching_walk_base_weight.2]
  norm_num

/-- Symmetric rational data on `Fin 4` with optimal radius `5 / 8`. -/
def ex4Weighted (i j : Fin 4) : ℚ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 3 / 2
  | 2, 3 | 3, 2 => 1
  | _, _ => 0

theorem ex4Weighted_symm : ∀ i j : Fin 4, i ≠ j → ex4Weighted i j = ex4Weighted j i := by
  intro i j _
  fin_cases i <;> fin_cases j <;> rfl

-- The layer-table DP returns `5 / 8` for `ex4Weighted`.
#guard optimalRadiusExec ex4Weighted == (5 / 8 : ℚ)

/-- For `ex4Weighted`, the optimal radius is `5 / 8`, with a rational potential, a zero-weight closed walk, and no smaller real radius. -/
theorem example_ex4Weighted_optimalRadius :
    optimalRadius ex4Weighted = 5 / 8 ∧
    optimalRadiusExec ex4Weighted = 5 / 8 ∧
    GaugePaths.ex4NegativeWalk.weight
      (GaugePaths.gaugeWeight ex4Weighted (optimalRadius ex4Weighted)) = 0 ∧
    (∃ p : Fin 4 → ℚ, ∀ i j : Fin 4, i ≠ j → |ex4Weighted i j - p i - p j| ≤ 5 / 8) ∧
    (∀ r : ℝ, r < ((5 / 8 : ℚ) : ℝ) →
      ¬ ∃ p : Fin 4 → ℝ, ∀ i j : Fin 4, i ≠ j → |(ex4Weighted i j : ℝ) - p i - p j| ≤ r) := by
  have hwalk :
      GaugePaths.ex4NegativeWalk.weight (GaugePaths.gaugeWeight ex4Weighted 0) = -(5 : ℚ) / 2 := by
    simp only [GaugePaths.ex4NegativeWalk, PotentialPaths.Walk.weight, GaugePaths.gaugeWeight,
      ex4Weighted]
    norm_num
  have hpot :
      ∃ p : Fin 4 → ℚ, ∀ i j : Fin 4, i ≠ j → |ex4Weighted i j - p i - p j| ≤ 5 / 8 := by
    refine ⟨fun i => if i.val < 2 then 7 / 16 else 3 / 16, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ex4Weighted, abs_le] <;> norm_num
  have hopt : optimalRadius ex4Weighted = 5 / 8 := by
    apply le_antisymm
    · exact (exists_rat_iff_optimalRadius_le ex4Weighted_symm (by norm_num)).mp hpot
    · have hbound :=
        walk_ratio_le_optimalRadius ex4Weighted GaugePaths.ex4NegativeWalk
          (by rw [ex4Matching_walk_base_weight.1]; decide)
          (by rw [ex4Matching_walk_base_weight.1]; decide)
      rw [ex4Matching_walk_base_weight.1, hwalk] at hbound
      norm_num at hbound
      exact hbound
  refine ⟨hopt, ?_, ?_, hpot, ?_⟩
  · rw [optimalRadiusExec_eq_optimalRadius, hopt]
  · rw [hopt, walk_weight_gaugeWeight, ex4Matching_walk_base_weight.1, hwalk]
    norm_num
  · intro r hr
    apply not_exists_real_lt_optimalRadius (c := ex4Weighted)
    simpa [hopt] using hr

end Examples

end GaugeRadius

#print axioms GaugeRadius.gaugeWeight_eq_zero_add
#print axioms GaugeRadius.walk_weight_gaugeWeight
#print axioms GaugeRadius.walk_weight_gaugeWeight_real
#print axioms GaugeRadius.dpLayer_le_walk_weight
#print axioms GaugeRadius.dpLayer_exists_walk
#print axioms GaugeRadius.optimalRadius_le_iff
#print axioms GaugeRadius.exists_zero_weight_closed_walk_of_pos
#print axioms GaugeRadius.solve_some_of_optimalRadius_le
#print axioms GaugeRadius.optimalRadius_attained_rat
#print axioms GaugeRadius.optimalRadius_le_of_exists_real_of_nonneg
#print axioms GaugeRadius.optimalRadius_le_of_exists_real
#print axioms GaugeRadius.not_exists_real_lt_optimalRadius_of_nonneg
#print axioms GaugeRadius.not_exists_real_lt_optimalRadius
#print axioms GaugeRadius.exists_rat_iff_optimalRadius_le
#print axioms GaugeRadius.exists_real_iff_optimalRadius_le
#print axioms GaugeRadius.exists_real_iff_optimalRadius_le_of_nontrivial
#print axioms GaugeRadius.optimalRadiusExec_eq_optimalRadius
#print axioms GaugeRadius.example_ex4Matching_optimalRadius
#print axioms GaugeRadius.example_ex4Matching_exec
#print axioms GaugeRadius.example_ex4Matching_tight_walk
#print axioms GaugeRadius.example_ex4Weighted_optimalRadius
