import PrismUnpriced
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Sum

/-!
Exact-budget bounds for odd two-layer prisms from simultaneous vertical gaps and subtour cuts.
-/

namespace PrismExactPrice

open LiteralLifting LiftedSubtour PrismSigned PrismDefect PrismPrice PrismSharpPrice PrismUnpriced

section Definitions

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Simultaneous vertical gap on index set `T` on layer `b` for arc set `S`. -/
def vertGapSet (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) (T : Finset I) : ℝ :=
  ∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card * m (S ∪ U.image (vertArc b))

/-- Elementary symmetric sum of `r`-fold vertical gaps on subset `R`. -/
def elemVertGap (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) (R : Finset I) (r : ℕ) : ℝ :=
  ∑ T ∈ R.powersetCard r, vertGapSet m b S T

/-- Recursive weight of `r`-fold vertical gaps at odd-size parameter `k`. -/
noncomputable def elemCoeff : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, 1 => 1
  | 1, _ => 0
  | _ + 2, 0 => 0
  | _ + 2, 1 => 1
  | k + 2, r + 2 =>
      (((2 * (k + 1) + 3 - (r + 2) : ℕ) : ℝ) * elemCoeff (k + 1) (r + 2) +
        ((r + 2 : ℕ) : ℝ) * elemCoeff (k + 1) (r + 1)) / (2 * ((k + 1 : ℕ) : ℝ) + 3)

/-- Lifted bound that limits simultaneous vertical gaps to `K` or less on layer `b`. -/
structure GapBounded (m : Finset (P I × P I) → ℝ) (b : Bool) (K d : ℕ) : Prop where
  step_le :
    ∀ T : Finset I, 1 ≤ T.card → T.card < K →
      ∑ i ∈ Tᶜ, vertGapSet m b ∅ (insert i T) ≤
        ((K - T.card : ℕ) : ℝ) * vertGapSet m b ∅ T
  vanish_gt :
    ∀ T : Finset I, K < T.card → T.card ≤ d → vertGapSet m b ∅ T = 0

end Definitions

section VertGapSetHelpers

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem vertGapSet_empty (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) :
    vertGapSet m b S ∅ = m S := by
  simp [vertGapSet]

omit [Fintype I] in
private theorem vertGapSet_insert (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) {u : I} {T : Finset I} (hu : u ∉ T) :
    vertGapSet m b S (insert u T) =
      vertGapSet m b S T - vertGapSet m b (insert (vertArc b u) S) T := by
  unfold vertGapSet
  rw [Finset.powerset_insert]
  have hdisj : Disjoint T.powerset (T.powerset.image (insert u)) := by
    rw [Finset.disjoint_left]
    intro A hA hImg
    rcases Finset.mem_image.mp hImg with ⟨B, _, rfl⟩
    exact hu (Finset.mem_powerset.mp hA (Finset.mem_insert_self u B))
  rw [Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert u) (T.powerset : Set (Finset I)) := by
    intro A hA B hB hab
    have huA : u ∉ A := fun h => hu (Finset.mem_powerset.mp hA h)
    have huB : u ∉ B := fun h => hu (Finset.mem_powerset.mp hB h)
    have h1 := congrArg (fun X => X.erase u) hab
    simpa [Finset.erase_insert huA, Finset.erase_insert huB] using h1
  rw [Finset.sum_image hinj]
  have hterm :
      ∑ U ∈ T.powerset,
          (-1 : ℝ) ^ (insert u U).card * m (S ∪ (insert u U).image (vertArc b)) =
        - ∑ U ∈ T.powerset,
          (-1 : ℝ) ^ U.card * m (insert (vertArc b u) S ∪ U.image (vertArc b)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun U hU => ?_
    have huU : u ∉ U := fun h => hu (Finset.mem_powerset.mp hU h)
    rw [Finset.card_insert_of_not_mem huU, pow_succ, Finset.image_insert,
      Finset.union_insert, Finset.insert_union]
    ring
  rw [hterm, sub_eq_add_neg]

omit [Fintype I] in
private theorem vertGapSet_singleton (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) (u : I) :
    vertGapSet m b S {u} = vertGap m b S u := by
  have h0 : ({u} : Finset I) = insert u ∅ := rfl
  rw [h0, vertGapSet_insert m b S (Finset.not_mem_empty u), vertGapSet_empty, vertGapSet_empty,
    vertGap]

omit [Fintype I] in
private theorem vertGapSet_pair (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) {u i : I} (hne : u ≠ i) :
    vertGapSet m b S {u, i} = pairVertGap m b S u i := by
  have hu : u ∉ ({i} : Finset I) := by simp [hne]
  rw [vertGapSet_insert m b S hu, vertGapSet_singleton, vertGapSet_singleton]
  simp [pairVertGap, eval, vertGap]

omit [Fintype I] in
private theorem vertGapSet_toFinset_eq_eval (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) (l : List I) (hnd : l.Nodup) :
    vertGapSet m b S l.toFinset = eval m S (l.map (vertArc b)) := by
  induction l generalizing S with
  | nil =>
    simp [vertGapSet_empty, eval]
  | cons u l ih =>
    rw [List.nodup_cons] at hnd
    have hu : u ∉ l.toFinset := by
      simpa [List.mem_toFinset] using hnd.1
    simp only [List.toFinset_cons, List.map_cons, eval]
    rw [vertGapSet_insert m b S hu, ih S hnd.2, ih (insert (vertArc b u) S) hnd.2]

private theorem vertGapSet_feasible
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {T : Finset I} (hbudget : S.card + T.card ≤ L) :
    feasible (vertGapSet m b S T) (fun p q => vertGapSet m b (insert (p, q) S) T) := by
  set l : List I := T.toList
  have hnd : l.Nodup := Finset.nodup_toList T
  have hto : l.toFinset = T := Finset.toList_toFinset T
  have hlen : (l.map (vertArc b)).length = T.card := by
    simp [l, Finset.length_toList]
  have hF := hfeas S (l.map (vertArc b)) (by omega)
  have hq : eval m S (l.map (vertArc b)) = vertGapSet m b S T := by
    rw [← vertGapSet_toFinset_eq_eval m b S l hnd, hto]
  have hx : (fun p q => eval m (insert (p, q) S) (l.map (vertArc b))) =
      (fun p q => vertGapSet m b (insert (p, q) S) T) := by
    funext p q
    rw [← vertGapSet_toFinset_eq_eval m b (insert (p, q) S) l hnd, hto]
  rwa [hq, hx] at hF

private theorem vertGapSet_nonneg
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {T : Finset I} (hbudget : S.card + T.card ≤ L) :
    0 ≤ vertGapSet m b S T :=
  (vertGapSet_feasible m L b hfeas hbudget).nonneg_q

private theorem vertGapSet_nonneg_of_pos
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {T : Finset I} (hpos : 1 ≤ T.card)
    (hbudget : S.card + T.card ≤ L + 1) :
    0 ≤ vertGapSet m b S T := by
  rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨u, hu⟩
  have hcard : (T.erase u).card = T.card - 1 := Finset.card_erase_of_mem hu
  have hF := vertGapSet_feasible m L b hfeas (S := S) (T := T.erase u) (by omega)
  have hins : insert u (T.erase u) = T := Finset.insert_erase hu
  rw [← hins, vertGapSet_insert m b S (Finset.not_mem_erase u T)]
  exact sub_nonneg.mpr (hF.le_q (u, b) (u, !b))

private theorem vertGapSet_antitone
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {U T : Finset I} (hsub : U ⊆ T)
    (hbudget : S.card + T.card ≤ L + 1) :
    vertGapSet m b S T ≤ vertGapSet m b S U := by
  induction hdiff : (T \ U).card generalizing T with
  | zero =>
    have heq : T = U := by
      have h1 : T \ U = ∅ := Finset.card_eq_zero.mp hdiff
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1) hsub
    rw [heq]
  | succ k ih =>
    have hne : (T \ U).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨u, hu⟩
    have huT : u ∈ T := (Finset.mem_sdiff.mp hu).1
    have huU : u ∉ U := (Finset.mem_sdiff.mp hu).2
    set T' : Finset I := T.erase u
    have hsub' : U ⊆ T' := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxu => huU (hxu ▸ hx), hsub hx⟩
    have hcard' : T'.card = T.card - 1 := Finset.card_erase_of_mem huT
    have hdiff' : (T' \ U).card = k := by
      have hsdiff : T' \ U = (T \ U).erase u := by
        ext x
        simp only [T', Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [hsdiff, Finset.card_erase_of_mem hu, hdiff]
      omega
    have hstep : vertGapSet m b S T ≤ vertGapSet m b S T' := by
      have hins : insert u T' = T := Finset.insert_erase huT
      have hTcard : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, huT⟩
      have hF := vertGapSet_feasible m L b hfeas (S := S) (T := T') (by omega)
      rw [← hins, vertGapSet_insert m b S (Finset.not_mem_erase u T)]
      exact sub_le_self _ (hF.nonneg_x (u, b) (u, !b))
    have hih := ih hsub' (by omega) hdiff'
    exact le_trans hstep hih

omit [Fintype I] in
private theorem powersetCard_one_eq_image (R : Finset I) :
    R.powersetCard 1 = R.image (fun i => ({i} : Finset I)) := by
  ext T
  simp only [Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hcard⟩
    rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩
    exact ⟨i, hsub (Finset.mem_singleton_self i), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Finset.singleton_subset_iff.mpr hi, Finset.card_singleton i⟩

omit [Fintype I] in
private theorem sum_erase_powersetCard (R : Finset I) (r : ℕ) (f : Finset I → ℝ) :
    ∑ u ∈ R, ∑ T ∈ (R.erase u).powersetCard r, f T =
      ((R.card - r : ℕ) : ℝ) * ∑ T ∈ R.powersetCard r, f T := by
  have hinner : ∀ u ∈ R,
      ∑ T ∈ (R.erase u).powersetCard r, f T =
        ∑ T ∈ R.powersetCard r, if u ∉ T then f T else 0 := by
    intro u _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase]
    tauto
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hsub : T ⊆ R := (Finset.mem_powersetCard.mp hT).1
  have hcardT : T.card = r := (Finset.mem_powersetCard.mp hT).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : R.filter (fun u => u ∉ T) = R \ T := by
    ext u
    simp [Finset.mem_sdiff]
  rw [hfilt, Finset.card_sdiff hsub, hcardT]

omit [Fintype I] in
private theorem sum_insert_powersetCard (R : Finset I) (r : ℕ) (f : Finset I → ℝ) :
    ∑ u ∈ R, ∑ T ∈ (R.erase u).powersetCard r, f (insert u T) =
      ((r + 1 : ℕ) : ℝ) * ∑ U ∈ R.powersetCard (r + 1), f U := by
  have hinner : ∀ u ∈ R,
      ∑ T ∈ (R.erase u).powersetCard r, f (insert u T) =
        ∑ U ∈ R.powersetCard (r + 1), if u ∈ U then f U else 0 := by
    intro u hu
    have hinj : Set.InjOn (insert u) (((R.erase u).powersetCard r : Finset (Finset I)) : Set (Finset I)) := by
      intro A hA B hB hab
      have huA : u ∉ A := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hA).1).2
      have huB : u ∉ B := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hB).1).2
      have h1 := congrArg (fun X => X.erase u) hab
      simpa [Finset.erase_insert huA, Finset.erase_insert huB] using h1
    rw [← Finset.sum_image hinj, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext U
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨T, ⟨hTsub, hTcard⟩, rfl⟩
      have huT : u ∉ T := (Finset.subset_erase.mp hTsub).2
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hu, Finset.Subset.trans hTsub (Finset.erase_subset u R)⟩, ?_⟩,
        Finset.mem_insert_self u T⟩
      rw [Finset.card_insert_of_not_mem huT, hTcard]
    · rintro ⟨⟨hUsub, hUcard⟩, huU⟩
      refine ⟨U.erase u, ⟨?_, ?_⟩, Finset.insert_erase huU⟩
      · exact Finset.subset_erase.mpr ⟨Finset.Subset.trans (Finset.erase_subset u U) hUsub,
          Finset.not_mem_erase u U⟩
      · rw [Finset.card_erase_of_mem huU, hUcard]
        omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hsub : U ⊆ R := (Finset.mem_powersetCard.mp hU).1
  have hcardU : U.card = r + 1 := (Finset.mem_powersetCard.mp hU).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : R.filter (fun u => u ∈ U) = U := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun hu => ⟨hsub hu, hu⟩⟩
  rw [hfilt, hcardU]

omit [Fintype I] in
private theorem elemVertGap_one (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) (R : Finset I) :
    elemVertGap m b S R 1 = ∑ i ∈ R, vertGap m b S i := by
  unfold elemVertGap
  rw [powersetCard_one_eq_image]
  have hinj : Set.InjOn (fun i : I => ({i} : Finset I)) (R : Set I) := fun _ _ _ _ h =>
    Finset.singleton_injective h
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun i _ => vertGapSet_singleton m b S i

omit [Fintype I] in
private theorem two_mul_elemVertGap_two (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) (R : Finset I) :
    2 * elemVertGap m b S R 2 = ∑ u ∈ R, ∑ i ∈ R.erase u, pairVertGap m b S u i := by
  have h := sum_insert_powersetCard R 1 (vertGapSet m b S)
  have hcast : (((1 + 1 : ℕ) : ℝ)) = 2 := by norm_num
  rw [hcast] at h
  unfold elemVertGap
  rw [← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [powersetCard_one_eq_image]
  have hinj : Set.InjOn (fun i : I => ({i} : Finset I)) ((R.erase u : Finset I) : Set I) :=
    fun _ _ _ _ heq => Finset.singleton_injective heq
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact vertGapSet_pair m b S (Finset.ne_of_mem_erase hi).symm

private theorem elemVertGap_nonneg
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {R : Finset I} {r : ℕ} (hr : 1 ≤ r)
    (hbudget : S.card + r ≤ L + 1) :
    0 ≤ elemVertGap m b S R r := by
  refine Finset.sum_nonneg fun T hT => ?_
  have hcard : T.card = r := (Finset.mem_powersetCard.mp hT).2
  exact vertGapSet_nonneg_of_pos m L b hfeas (by omega) (by omega)

end VertGapSetHelpers

section ElemCoeffBounds

/-- The weight of `0`-fold vertical gaps is `0`. -/
theorem elemCoeff_zero_right (k : ℕ) : elemCoeff k 0 = 0 := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- The weight of `1`-fold vertical gaps is `1` for each `k ≥ 1`. -/
theorem elemCoeff_one {k : ℕ} (hk : 1 ≤ k) : elemCoeff k 1 = 1 := by
  match k with
  | 0 => omega
  | 1 => rfl
  | _ + 2 => rfl

/-- The weight `elemCoeff k r` equals `0` when `k < r`. -/
theorem elemCoeff_of_gt : ∀ {k r : ℕ}, k < r → elemCoeff k r = 0
  | 0, _, _ => rfl
  | 1, r, hr => by
    match r with
    | 0 => omega
    | 1 => omega
    | _ + 2 => rfl
  | k + 2, 0, hr => by omega
  | k + 2, 1, hr => by omega
  | k + 2, r + 2, hr => by
    have h1 : elemCoeff (k + 1) (r + 2) = 0 := elemCoeff_of_gt (by omega)
    have h2 : elemCoeff (k + 1) (r + 1) = 0 := elemCoeff_of_gt (by omega)
    rw [elemCoeff, h1, h2]
    ring

/-- For `k ≥ 1`, `elemCoeff k 2` equals `2 * (k - 1) / (2 * k + 1)`. -/
theorem elemCoeff_two {k : ℕ} (hk : 1 ≤ k) :
    elemCoeff k 2 = 2 * ((k - 1 : ℕ) : ℝ) / (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change elemCoeff 1 2 = _
      simp [elemCoeff]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
      have hih := ih hk1
      have h1 : elemCoeff (k' + 1) 1 = 1 := elemCoeff_one hk1
      change (((2 * (k' + 1) + 3 - 2 : ℕ) : ℝ) * elemCoeff (k' + 1) 2 +
          ((2 : ℕ) : ℝ) * elemCoeff (k' + 1) 1) / (2 * ((k' + 1 : ℕ) : ℝ) + 3) =
        2 * ((k' + 1 : ℕ) : ℝ) / (2 * ((k' + 2 : ℕ) : ℝ) + 1)
      rw [hih, h1]
      have hne1 : (2 * ((k' + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (2 * ((k' + 1 : ℕ) : ℝ) + 3) ≠ 0 := by positivity
      have hsub : 2 * (k' + 1) + 3 - 2 = 2 * (k' + 1) + 1 := by omega
      have hsub2 : k' + 1 - 1 = k' := by omega
      rw [hsub, hsub2]
      push_cast
      field_simp [hne1, hne2]
      ring

/-- Each coefficient `elemCoeff k r` is `0` or more. -/
theorem elemCoeff_nonneg : ∀ k r : ℕ, (0 : ℝ) ≤ elemCoeff k r
  | 0, _ => by simp [elemCoeff]
  | 1, 0 => by simp [elemCoeff]
  | 1, 1 => by simp [elemCoeff]
  | 1, _ + 2 => by simp [elemCoeff]
  | _ + 2, 0 => by simp [elemCoeff]
  | _ + 2, 1 => by simp [elemCoeff]
  | k + 2, r + 2 => by
    rw [elemCoeff]
    have h1 := elemCoeff_nonneg (k + 1) (r + 2)
    have h2 := elemCoeff_nonneg (k + 1) (r + 1)
    have hden : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 3 := by positivity
    exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h1)
      (mul_nonneg (Nat.cast_nonneg _) h2)) (le_of_lt hden)

/-- Each coefficient `elemCoeff k r` is `1` or less. -/
theorem elemCoeff_le_one : ∀ k r : ℕ, elemCoeff k r ≤ 1
  | 0, _ => by simp [elemCoeff]
  | 1, 0 => by simp [elemCoeff]
  | 1, 1 => by simp [elemCoeff]
  | 1, _ + 2 => by simp [elemCoeff]
  | _ + 2, 0 => by simp [elemCoeff]
  | _ + 2, 1 => by simp [elemCoeff]
  | k + 2, r + 2 => by
    by_cases hgt : k + 2 < r + 2
    · rw [elemCoeff_of_gt hgt]
      exact zero_le_one
    · rw [elemCoeff]
      have h1 := elemCoeff_le_one (k + 1) (r + 2)
      have h2 := elemCoeff_le_one (k + 1) (r + 1)
      have hden : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 3 := by positivity
      rw [div_le_one hden]
      have hle : r + 2 ≤ 2 * (k + 1) + 3 := by omega
      have hsum_nat : (2 * (k + 1) + 3 - (r + 2)) + (r + 2) = 2 * (k + 1) + 3 :=
        Nat.sub_add_cancel hle
      have hsum :
          ((2 * (k + 1) + 3 - (r + 2) : ℕ) : ℝ) + ((r + 2 : ℕ) : ℝ) =
            2 * ((k + 1 : ℕ) : ℝ) + 3 := by
        exact_mod_cast hsum_nat
      have hm1 :
          ((2 * (k + 1) + 3 - (r + 2) : ℕ) : ℝ) * elemCoeff (k + 1) (r + 2) ≤
            ((2 * (k + 1) + 3 - (r + 2) : ℕ) : ℝ) := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have hm2 :
          ((r + 2 : ℕ) : ℝ) * elemCoeff (k + 1) (r + 1) ≤ ((r + 2 : ℕ) : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (r + 2))
        linarith
      linarith

end ElemCoeffBounds

section SubtourForest

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem sum_prism_layers (f : P I → ℝ) (b : Bool) :
    ∑ v : P I, f v = (∑ j : I, f (j, b)) + ∑ j : I, f (j, !b) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  cases b
  · exact add_comm _ _
  · rfl

/-- The subtour cut on `U × {b}` bounds the horizontal weight inside `U` by `2 * (U.card - 1) * q`. -/
theorem sum_horiz_subset_le
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {N : List (P I × P I)} (hbudget : S.card + N.length ≤ L)
    {U : Finset I} (hU : U.Nonempty) :
    ∑ i ∈ U, ∑ j ∈ U, eval m (insert (horizArc b i j) S) N ≤
      2 * ((U.card - 1 : ℕ) : ℝ) * eval m S N := by
  have hF := hfeas S N hbudget
  set q : ℝ := eval m S N
  set x : P I → P I → ℝ := fun p r => eval m (insert (p, r) S) N
  set f : P I → Bool := fun p => decide (p.2 = b ∧ p.1 ∈ U)
  rcases hU with ⟨u₀, hu₀⟩
  have hnt : ∃ p r : P I, f p ≠ f r := by
    refine ⟨(u₀, b), (u₀, !b), ?_⟩
    have h1 : f (u₀, b) = true := by simp [f, hu₀]
    have h2 : f (u₀, !b) = false := by
      have hne : (!b) ≠ b := by cases b <;> simp
      simp [f, hne]
    rw [h1, h2]
    decide
  have hsub := hF.subtour f hnt
  set A : Finset (P I) := Finset.univ.filter (fun p => f p = true)
  set B : Finset (P I) := Finset.univ.filter (fun p => f p = false)
  have hsplit_outer :
      ∑ p : P I, ∑ r ∈ Finset.univ.filter (fun r => f p ≠ f r), x p r =
        (∑ p ∈ A, ∑ r ∈ B, x p r) + ∑ p ∈ B, ∑ r ∈ A, x p r := by
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => f p = true)
      (fun p => ∑ r ∈ Finset.univ.filter (fun r => f p ≠ f r), x p r)
    rw [← hpart]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hfp : f p = true := (Finset.mem_filter.mp hp).2
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hfp]
      cases f r <;> simp
    · have hnot : Finset.univ.filter (fun p : P I => ¬f p = true) = B := by
        ext p
        simp [B]
      rw [hnot]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hfp : f p = false := (Finset.mem_filter.mp hp).2
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hfp]
      cases f r <;> simp
  have hsymm_ab : ∑ p ∈ B, ∑ r ∈ A, x p r = ∑ p ∈ A, ∑ r ∈ B, x p r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => hF.symm r p
  have hcut_eq :
      (1 / 2 : ℝ) * ∑ p : P I, ∑ r ∈ Finset.univ.filter (fun r => f p ≠ f r), x p r =
        ∑ p ∈ A, ∑ r ∈ B, x p r := by
    rw [hsplit_outer, hsymm_ab]
    ring
  have hrow_A :
      (∑ p ∈ A, ∑ r ∈ A, x p r) + ∑ p ∈ A, ∑ r ∈ B, x p r = 2 * (A.card : ℝ) * q := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ p ∈ A, (∑ r ∈ A, x p r) + ∑ r ∈ B, x p r = 2 * q := by
      intro p _
      have hnot : Finset.univ.filter (fun r : P I => ¬f r = true) = B := by
        ext r
        simp [B]
      rw [← hnot, Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => f r = true)]
      exact hF.row_sum p
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have hA_eq : A = U.image (fun i => (i, b)) := by
    ext ⟨i, c⟩
    simp only [A, f, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hi⟩
      exact ⟨i, hi, rfl, rfl⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      exact ⟨rfl, hj⟩
  have hinj : Set.InjOn (fun i : I => (i, b)) (U : Set I) := fun _ _ _ _ h =>
    congrArg Prod.fst h
  have hAcard : A.card = U.card := by
    rw [hA_eq, Finset.card_image_of_injOn hinj]
  have hAA : ∑ p ∈ A, ∑ r ∈ A, x p r = ∑ i ∈ U, ∑ j ∈ U, x (i, b) (j, b) := by
    rw [hA_eq, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image hinj]
  have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hcast : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
    rw [Nat.cast_sub hUpos, Nat.cast_one]
  rw [hcut_eq] at hsub
  rw [hAcard, hAA] at hrow_A
  rw [hcast]
  change ∑ i ∈ U, ∑ j ∈ U, x (i, b) (j, b) ≤ 2 * ((U.card : ℝ) - 1) * q
  linarith

/-- Each two-star on layer `b` sets the vertical arc weight at its center to `0`. -/
theorem eval_two_star_vert_eq_zero
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {N : List (P I × P I)} (hbudget : S.card + N.length ≤ L)
    {u v₁ v₂ : I} (hne : v₁ ≠ v₂)
    (hv₁ : horizArc b u v₁ ∈ S) (hv₂ : horizArc b u v₂ ∈ S) :
    eval m (insert (vertArc b u) S) N = 0 := by
  have hF := hfeas S N hbudget
  by_cases hu1 : v₁ = u
  · subst hu1
    have hq0 : eval m S N = 0 := by
      have h1 := hF.diag (v₁, b)
      rwa [show ((v₁, b), (v₁, b)) = horizArc b v₁ v₁ from rfl, Finset.insert_eq_of_mem hv₁] at h1
    exact le_antisymm (hq0 ▸ hF.le_q (v₁, b) (v₁, !b)) (hF.nonneg_x (v₁, b) (v₁, !b))
  · by_cases hu2 : v₂ = u
    · subst hu2
      have hq0 : eval m S N = 0 := by
        have h1 := hF.diag (v₂, b)
        rwa [show ((v₂, b), (v₂, b)) = horizArc b v₂ v₂ from rfl, Finset.insert_eq_of_mem hv₂] at h1
      exact le_antisymm (hq0 ▸ hF.le_q (v₂, b) (v₂, !b)) (hF.nonneg_x (v₂, b) (v₂, !b))
    · set T : Finset (P I) := {(v₁, b), (v₂, b), (u, !b)}
      have hsub : ∑ w ∈ T, eval m (insert ((u, b), w) S) N ≤
          ∑ w : P I, eval m (insert ((u, b), w) S) N :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          fun w _ _ => hF.nonneg_x (u, b) w
      have hbne : b ≠ !b := by cases b <;> simp
      have h12 : (v₁, b) ∉ ({(v₂, b), (u, !b)} : Finset (P I)) := by
        simp [hne, hbne]
      have h23 : (v₂, b) ∉ ({(u, !b)} : Finset (P I)) := by
        simp [hbne]
      have hsumT :
          ∑ w ∈ T, eval m (insert ((u, b), w) S) N =
            eval m (insert (horizArc b u v₁) S) N +
              eval m (insert (horizArc b u v₂) S) N +
              eval m (insert (vertArc b u) S) N := by
        simp only [T, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton,
          horizArc, vertArc]
        ring
      rw [hsumT, Finset.insert_eq_of_mem hv₁, Finset.insert_eq_of_mem hv₂,
        hF.row_sum (u, b)] at hsub
      exact le_antisymm (by linarith) (hF.nonneg_x (u, b) (u, !b))

/-- Each three-star on layer `b` has weight `0` at signed budget `L`. -/
theorem eval_three_star_eq_zero
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {N : List (P I × P I)} (hbudget : S.card + N.length ≤ L)
    {u v₁ v₂ v₃ : I} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hv₁ : horizArc b u v₁ ∈ S) (hv₂ : horizArc b u v₂ ∈ S) :
    eval m (insert (horizArc b u v₃) S) N = 0 := by
  have hF := hfeas S N hbudget
  set T : Finset (P I) := {(v₁, b), (v₂, b), (v₃, b)}
  have hsub : ∑ w ∈ T, eval m (insert ((u, b), w) S) N ≤
      ∑ w : P I, eval m (insert ((u, b), w) S) N :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      fun w _ _ => hF.nonneg_x (u, b) w
  have hm1 : (v₁, b) ∉ ({(v₂, b), (v₃, b)} : Finset (P I)) := by simp [h12, h13]
  have hm2 : (v₂, b) ∉ ({(v₃, b)} : Finset (P I)) := by simp [h23]
  have hsumT :
      ∑ w ∈ T, eval m (insert ((u, b), w) S) N =
        eval m (insert (horizArc b u v₁) S) N +
          eval m (insert (horizArc b u v₂) S) N +
          eval m (insert (horizArc b u v₃) S) N := by
    simp only [T, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton, horizArc]
    ring
  rw [hsumT, Finset.insert_eq_of_mem hv₁, Finset.insert_eq_of_mem hv₂,
    hF.row_sum (u, b)] at hsub
  exact le_antisymm (by linarith) (hF.nonneg_x (u, b) (v₃, b))

/-- Each horizontal cycle on layer `b` has weight `0` when its path is in `S`. -/
theorem eval_cycle_eq_zero
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {N : List (P I × P I)} (hbudget : S.card + N.length ≤ L)
    (l : List I) (hnd : l.Nodup) (hlen : 3 ≤ l.length)
    (hpath : ∀ t : ℕ, (ht : t + 1 < l.length) → horizArc b l[t] l[t + 1] ∈ S) :
    eval m (insert (horizArc b (l[l.length - 1]'(by omega)) (l[0]'(by omega))) S) N = 0 := by
  have hF := hfeas S N hbudget
  set U : Finset I := l.toFinset
  have hUcard : U.card = l.length := List.toFinset_card_of_nodup hnd
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hsub := sum_horiz_subset_le m L b hfeas hbudget hUne
  set n : ℕ := l.length
  set fwd : Fin n → I × I := fun t => (l[t.1], l[(t.1 + 1) % n]'(Nat.mod_lt _ (by omega)))
  set bwd : Fin n → I × I := fun t => (l[(t.1 + 1) % n]'(Nat.mod_lt _ (by omega)), l[t.1])
  have hget_inj : ∀ i j : Fin n, l[i.1] = l[j.1] → i = j := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hfwd_inj : Function.Injective fwd := by
    intro i j hij
    exact hget_inj i j (congrArg Prod.fst hij)
  have hbwd_inj : Function.Injective bwd := by
    intro i j hij
    exact hget_inj i j (congrArg Prod.snd hij)
  set Fset : Finset (I × I) := Finset.univ.image fwd
  set Bset : Finset (I × I) := Finset.univ.image bwd
  have hdisj : Disjoint Fset Bset := by
    rw [Finset.disjoint_left]
    intro p hpF hpB
    rcases Finset.mem_image.mp hpF with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hpB with ⟨j, _, hji⟩
    have h1 : l[i.1] = l[(j.1 + 1) % n]'(Nat.mod_lt _ (by omega)) :=
      (congrArg Prod.fst hji).symm
    have h2 : l[(i.1 + 1) % n]'(Nat.mod_lt _ (by omega)) = l[j.1] :=
      (congrArg Prod.snd hji).symm
    have hi : i.1 = (j.1 + 1) % n := (List.Nodup.getElem_inj_iff hnd).mp h1
    have hj : (i.1 + 1) % n = j.1 := (List.Nodup.getElem_inj_iff hnd).mp h2
    have hi_lt : i.1 < n := i.2
    have hj_lt : j.1 < n := j.2
    have hn3 : 3 ≤ n := hlen
    by_cases hjm : j.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hjm] at hi
      by_cases him : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt him] at hj
        omega
      · have heq : i.1 + 1 = n := by omega
        rw [heq, Nat.mod_self] at hj
        omega
    · have heq : j.1 + 1 = n := by omega
      rw [heq, Nat.mod_self] at hi
      have him : i.1 + 1 < n := by omega
      rw [Nat.mod_eq_of_lt him] at hj
      omega
  have hsub_prod : Fset ∪ Bset ⊆ U ×ˢ U := by
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),
        List.mem_toFinset.mpr (List.getElem_mem _)⟩
    · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),
        List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hle_prod :
      ∑ p ∈ Fset ∪ Bset, eval m (insert (horizArc b p.1 p.2) S) N ≤
        ∑ i ∈ U, ∑ j ∈ U, eval m (insert (horizArc b i j) S) N := by
    rw [← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_prod
      fun p _ _ => hF.nonneg_x (p.1, b) (p.2, b)
  have hsum_F :
      ∑ p ∈ Fset, eval m (insert (horizArc b p.1 p.2) S) N =
        ((n - 1 : ℕ) : ℝ) * eval m S N +
          eval m (insert (horizArc b (l[n - 1]'(by omega)) (l[0]'(by omega))) S) N := by
    rw [Finset.sum_image (fun i _ j _ h => hfwd_inj h)]
    set last : Fin n := ⟨n - 1, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ
      (fun t : Fin n => eval m (insert (horizArc b (fwd t).1 (fwd t).2) S) N)
      (Finset.mem_univ last)]
    have hlast_mod : (last.1 + 1) % n = 0 := by
      have h1 : last.1 + 1 = n := by dsimp only [last]; omega
      rw [h1, Nat.mod_self]
    have hlast_eq :
        eval m (insert (horizArc b (fwd last).1 (fwd last).2) S) N =
          eval m (insert (horizArc b (l[n - 1]'(by omega)) (l[0]'(by omega))) S) N := by
      simp [fwd, last, hlast_mod]
    have hrest :
        ∑ t ∈ Finset.univ.erase last,
            eval m (insert (horizArc b (fwd t).1 (fwd t).2) S) N =
          ((n - 1 : ℕ) : ℝ) * eval m S N := by
      have hterm : ∀ t ∈ Finset.univ.erase last,
          eval m (insert (horizArc b (fwd t).1 (fwd t).2) S) N = eval m S N := by
        intro t ht
        have hne : t ≠ last := Finset.ne_of_mem_erase ht
        have ht1 : t.1 + 1 < n := by
          have hlt : t.1 < n := t.2
          have hne' : t.1 ≠ n - 1 := fun h => hne (Fin.ext h)
          omega
        have hmod : (t.1 + 1) % n = t.1 + 1 := Nat.mod_eq_of_lt ht1
        have hmem : horizArc b (fwd t).1 (fwd t).2 ∈ S := by
          simpa [fwd, hmod] using hpath t.1 ht1
        rw [Finset.insert_eq_of_mem hmem]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
    rw [hlast_eq, hrest, add_comm]
  have hsum_B :
      ∑ p ∈ Bset, eval m (insert (horizArc b p.1 p.2) S) N =
        ∑ p ∈ Fset, eval m (insert (horizArc b p.1 p.2) S) N := by
    rw [Finset.sum_image (fun i _ j _ h => hbwd_inj h),
      Finset.sum_image (fun i _ j _ h => hfwd_inj h)]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact hF.symm ((bwd t).1, b) ((bwd t).2, b)
  rw [Finset.sum_union hdisj, hsum_B, hsum_F] at hle_prod
  rw [hUcard] at hsub
  have hnonneg :
      (0 : ℝ) ≤ eval m (insert (horizArc b (l[n - 1]'(by omega)) (l[0]'(by omega))) S) N :=
    hF.nonneg_x (l[n - 1]'(by omega), b) (l[0]'(by omega), b)
  exact le_antisymm (by linarith) hnonneg

/-- On an odd prism of size `2 * d + 1` with `d ≥ 1`, the subtour cut bounds `vertGapSum`. -/
theorem vertGapSum_le_subtour
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    vertGapSum (baseProj m) ≤ (2 * (d : ℝ) - 1) + diagSum (baseProj m) := by
  have hUne : (Finset.univ : Finset I).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
  have hsub := sum_horiz_subset_le m d true hfeas (S := ∅) (N := []) (by simp) hUne
  have hF := hfeas ∅ [] (by simp)
  have hrow : ∀ i : I,
      ∑ j : I, eval m (insert (horizArc true i j) ∅) [] =
        1 + (1 - baseProj m (i, true) (i, false)) -
          ∑ j ∈ Finset.univ.erase i, baseProj m (i, true) (j, false) := by
    intro i
    have hr := hF.row_sum (i, true)
    rw [sum_prism_layers _ true] at hr
    have hq : eval m ∅ [] = 1 := by simp [eval, hm0]
    have hother :
        baseProj m (i, true) (i, false) +
            ∑ j ∈ Finset.univ.erase i, baseProj m (i, true) (j, false) =
          ∑ j : I, eval m (insert ((i, true), (j, false)) ∅) [] := by
      simp only [eval, baseProj]
      exact Finset.add_sum_erase Finset.univ
        (fun j => m (insert ((i, true), (j, false)) ∅)) (Finset.mem_univ i)
    have hsame :
        ∑ j : I, eval m (insert (horizArc true i j) ∅) [] =
          ∑ j : I, eval m (insert ((i, true), (j, true)) ∅) [] := rfl
    have hbang : (!true) = false := rfl
    rw [hq, hbang, ← hother] at hr
    linarith
  rw [Finset.sum_congr rfl fun i _ => hrow i] at hsub
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, eval, hm0] at hsub
  rw [hcard] at hsub
  have hcast1 : ((2 * d + 1 : ℕ) : ℝ) = 2 * (d : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((2 * d + 1 - 1 : ℕ) : ℝ) = 2 * (d : ℝ) := by
    have hnat : 2 * d + 1 - 1 = 2 * d := by omega
    rw [hnat]
    push_cast
    ring
  rw [hcast1, hcast2] at hsub
  have hvg :
      vertGapSum (baseProj m) = (2 * (d : ℝ) + 1) - ∑ i : I, baseProj m (i, true) (i, false) := by
    unfold vertGapSum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcard, hcast1]
  unfold diagSum
  linarith

end SubtourForest

section ElemGapInduction

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem row_sum_eq_local
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card ≤ L) (u : I) :
    ∑ v : I, horiz m b S u v = m S + vertGap m b S u - diag m b S u := by
  have hF : feasible (m S) (fun p q => m (insert (p, q) S)) :=
    hfeas S [] (by simpa using hS)
  have hrow : ∑ w : P I, m (insert ((u, b), w) S) = 2 * m S := hF.row_sum (u, b)
  rw [sum_prism_layers (fun w => m (insert ((u, b), w) S)) b] at hrow
  have hother :
      m (insert (vertArc b u) S) + diag m b S u =
        ∑ j : I, m (insert ((u, b), (j, !b)) S) :=
    Finset.add_sum_erase Finset.univ (fun j => m (insert ((u, b), (j, !b)) S))
      (Finset.mem_univ u)
  rw [← hother] at hrow
  unfold vertGap horiz horizArc
  linarith

private theorem sum_horizChild_vertGapSet_le
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {T : Finset I} (hbudget : S.card + T.card ≤ L)
    {u : I} (hu : u ∉ T) (A : Finset I) :
    ∑ v ∈ A, vertGapSet m b (horizChild b S u v) T ≤
      vertGapSet m b S T + vertGapSet m b S (insert u T) := by
  have hF := vertGapSet_feasible m L b hfeas hbudget
  have hrow := hF.row_sum (u, b)
  rw [sum_prism_layers (fun w => vertGapSet m b (insert ((u, b), w) S) T) b] at hrow
  have hsub :
      ∑ v ∈ A, vertGapSet m b (horizChild b S u v) T ≤
        ∑ v : I, vertGapSet m b (insert ((u, b), (v, b)) S) T :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun v _ _ => hF.nonneg_x (u, b) (v, b)
  have hother :
      vertGapSet m b (insert (vertArc b u) S) T ≤
        ∑ j : I, vertGapSet m b (insert ((u, b), (j, !b)) S) T := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j => vertGapSet m b (insert ((u, b), (j, !b)) S) T) (Finset.mem_univ u)
    rw [← hsplit]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => hF.nonneg_x (u, b) (j, !b))
  have hins := vertGapSet_insert m b S hu
  linarith

private theorem boundary_erase_erase_local
    (m : Finset (P I × P I) → ℝ) (b : Bool) (c : Finset (P I × P I))
    {R : Finset I} {u v : I} (hu : u ∈ R) (hv : v ∈ R.erase u) (i : I) :
    boundary m b c ((R.erase u).erase v) i =
      boundary m b c R i + horiz m b c i u + horiz m b c i v := by
  have hne : v ≠ u := (Finset.mem_erase.mp hv).1
  have hvR : v ∈ R := (Finset.mem_erase.mp hv).2
  have hcompl : ((R.erase u).erase v)ᶜ = insert v (insert u Rᶜ) := by
    ext w
    simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
    by_cases hwv : w = v <;> by_cases hwu : w = u <;> simp [hwv, hwu]
  have hvnot : v ∉ insert u Rᶜ := by simp [hne, hvR]
  have hunot : u ∉ Rᶜ := by simp [hu]
  unfold boundary
  rw [hcompl, Finset.sum_insert hvnot, Finset.sum_insert hunot]
  ring

private theorem sum_horiz_le_vertGap_local
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {c : Finset (P I × P I)} (hc : c.card ≤ L) {S' : Finset I} {a b' : I}
    (hb' : b' ∉ S') (hfull : horiz m b c a b' = m c) :
    ∑ i ∈ S', horiz m b c i a ≤ vertGap m b c a := by
  have hF : feasible (m c) (fun p q => m (insert (p, q) c)) :=
    hfeas c [] (by simpa using hc)
  have hsub : S' ⊆ Finset.univ.erase b' := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun heq => hb' (heq ▸ hi), Finset.mem_univ i⟩
  have hsymm : ∑ i ∈ S', horiz m b c i a = ∑ i ∈ S', horiz m b c a i :=
    Finset.sum_congr rfl fun i _ => hF.symm (i, b) (a, b)
  have hle : ∑ i ∈ S', horiz m b c a i ≤ ∑ i ∈ Finset.univ.erase b', horiz m b c a i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hF.nonneg_x (a, b) (i, b)
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => horiz m b c a i) (Finset.mem_univ b')
  have hrow := row_sum_eq_local m L b hfeas hc a
  have hdiag : 0 ≤ diag m b c a :=
    Finset.sum_nonneg fun j _ => hF.nonneg_x (a, b) (j, !b)
  rw [hsymm]
  linarith

private theorem mass_add_vertGap_eq_local
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card ≤ L) {R : Finset I} {u : I} (hu : u ∈ R) :
    m S + vertGap m b S u =
      boundary m b S R u + ∑ v ∈ R.erase u, m (horizChild b S u v) := by
  have hF : feasible (m S) (fun p q => m (insert (p, q) S)) :=
    hfeas S [] (by simpa using hS)
  have hrow := row_sum_eq_local m L b hfeas hS u
  have hpart :
      ∑ v : I, horiz m b S u v =
        (∑ v ∈ Rᶜ, horiz m b S u v) + ∑ v ∈ R.erase u, m (horizChild b S u v) := by
    have hcompl := Finset.sum_add_sum_compl R (fun v => horiz m b S u v)
    have herase := Finset.add_sum_erase R (fun v => horiz m b S u v) hu
    dsimp only at herase
    have hdiag0 : horiz m b S u u = 0 := hF.diag (u, b)
    rw [hdiag0, zero_add] at herase
    rw [← hcompl, ← herase, add_comm]
    rfl
  unfold boundary
  linarith

private theorem sum_horizChild_insert_le_local
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L)
    (u : I) (A : Finset I) (e : P I × P I) :
    ∑ v ∈ A, m (insert e (horizChild b S u v)) ≤
      m (insert e S) + eval m (insert e S) [vertArc b u] := by
  set T : Finset (P I × P I) := insert e S
  have hT : T.card ≤ L := le_trans (Finset.card_insert_le e S) hS
  have hF : feasible (m T) (fun p q => m (insert (p, q) T)) :=
    hfeas T [] (by simpa using hT)
  have hcongr : ∑ v ∈ A, m (insert e (horizChild b S u v)) = ∑ v ∈ A, horiz m b T u v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [horizChild, horiz, T]
    rw [Finset.insert_comm]
  have hsub : ∑ v ∈ A, horiz m b T u v ≤ ∑ v : I, horiz m b T u v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun v _ _ => hF.nonneg_x (u, b) (v, b)
  have hdiag : 0 ≤ diag m b T u :=
    Finset.sum_nonneg fun j _ => hF.nonneg_x (u, b) (j, !b)
  have hrow := row_sum_eq_local m L b hfeas hT u
  have heval : eval m T [vertArc b u] = vertGap m b T u := by simp [eval, vertGap]
  rw [hcongr, heval]
  linarith

private theorem sum_horizChild_boundary_le_local
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L)
    (R : Finset I) (u : I) (A : Finset I) (i : I) :
    ∑ v ∈ A, boundary m b (horizChild b S u v) R i ≤
      boundary m b S R i + boundaryVertGap m b S R i u := by
  have hd :
      ∑ v ∈ A, diag m b (horizChild b S u v) i ≤
        diag m b S i +
          ∑ j ∈ Finset.univ.erase i, eval m (insert (diagArc b i j) S) [vertArc b u] := by
    unfold diag
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ =>
      sum_horizChild_insert_le_local m L b hfeas hS u A (diagArc b i j)
  have hh :
      ∑ v ∈ A, ∑ w ∈ Rᶜ, horiz m b (horizChild b S u v) i w ≤
        (∑ w ∈ Rᶜ, horiz m b S i w) +
          ∑ w ∈ Rᶜ, eval m (insert (horizArc b i w) S) [vertArc b u] := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ =>
      sum_horizChild_insert_le_local m L b hfeas hS u A (horizArc b i w)
  unfold boundary boundaryVertGap
  rw [Finset.sum_add_distrib]
  linarith

private theorem sum_horizChild_vertGap_eq_local
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L)
    {R : Finset I} {u : I} (hu : u ∈ R) (i : I) :
    ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) i =
      vertGap m b S i + pairVertGap m b S u i - boundaryVertGap m b S R u i := by
  have hFi := hfeas S [vertArc b i] (by simpa using hS)
  have hrow := hFi.row_sum (u, b)
  rw [sum_prism_layers (fun w => eval m (insert ((u, b), w) S) [vertArc b i]) b] at hrow
  have hsame :
      ∑ v : I, eval m (insert ((u, b), (v, b)) S) [vertArc b i] =
        (∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) i) +
          ∑ w ∈ Rᶜ, eval m (insert (horizArc b u w) S) [vertArc b i] := by
    have hcompl := Finset.sum_add_sum_compl R
      (fun v => eval m (insert ((u, b), (v, b)) S) [vertArc b i])
    have herase := Finset.add_sum_erase R
      (fun v => eval m (insert ((u, b), (v, b)) S) [vertArc b i]) hu
    dsimp only at herase
    have hdiag0 : eval m (insert ((u, b), (u, b)) S) [vertArc b i] = 0 := hFi.diag (u, b)
    rw [hdiag0, zero_add] at herase
    rw [← hcompl, ← herase]
    rfl
  have hother :
      ∑ j : I, eval m (insert ((u, b), (j, !b)) S) [vertArc b i] =
        eval m (insert (vertArc b u) S) [vertArc b i] +
          ∑ j ∈ Finset.univ.erase u, eval m (insert (diagArc b u j) S) [vertArc b i] :=
    (Finset.add_sum_erase Finset.univ
      (fun j => eval m (insert ((u, b), (j, !b)) S) [vertArc b i]) (Finset.mem_univ u)).symm
  have hpair :
      pairVertGap m b S u i =
        vertGap m b S i - eval m (insert (vertArc b u) S) [vertArc b i] := by
    simp [pairVertGap, eval, vertGap]
  have heval_i : eval m S [vertArc b i] = vertGap m b S i := by simp [eval, vertGap]
  rw [hsame, hother, heval_i] at hrow
  unfold boundaryVertGap
  linarith

private theorem sum_horizChild_vertGap_self_le_local
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ L)
    (A : Finset I) (u : I) :
    ∑ v ∈ A, vertGap m b (horizChild b S u v) u ≤ 2 * vertGap m b S u := by
  have hFu := hfeas S [vertArc b u] (by simpa using hS)
  have hrow := hFu.row_sum (u, b)
  rw [sum_prism_layers (fun w => eval m (insert ((u, b), w) S) [vertArc b u]) b] at hrow
  have hother : 0 ≤ ∑ j : I, eval m (insert ((u, b), (j, !b)) S) [vertArc b u] :=
    Finset.sum_nonneg fun j _ => hFu.nonneg_x (u, b) (j, !b)
  have hsub :
      ∑ v ∈ A, vertGap m b (horizChild b S u v) u ≤
        ∑ v : I, eval m (insert ((u, b), (v, b)) S) [vertArc b u] :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun v _ _ => hFu.nonneg_x (u, b) (v, b)
  have heval_u : eval m S [vertArc b u] = vertGap m b S u := by simp [eval, vertGap]
  rw [heval_u] at hrow
  linarith

omit [Fintype I] in
private theorem sum_offdiag_swap_local (R : Finset I) (F : I → I → ℝ) :
    ∑ u ∈ R, ∑ i ∈ R.erase u, F u i = ∑ u ∈ R, ∑ i ∈ R.erase u, F i u := by
  have h1 : ∀ u ∈ R, ∑ i ∈ R.erase u, F u i = ∑ i ∈ R, if i ≠ u then F u i else 0 := by
    intro u _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp [Finset.mem_erase, and_comm]
  have h2 : ∀ u ∈ R, ∑ i ∈ R.erase u, F i u = ∑ i ∈ R, if i ≠ u then F i u else 0 := by
    intro u _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp [Finset.mem_erase, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : u = i <;> simp [h, eq_comm]

omit [Fintype I] in
private theorem sum_erase_powersetCard_swap (A : Finset I) (r : ℕ) (F : I → Finset I → ℝ) :
    ∑ v ∈ A, ∑ T ∈ (A.erase v).powersetCard r, F v T =
      ∑ T ∈ A.powersetCard r, ∑ v ∈ A \ T, F v T := by
  have h1 : ∀ v ∈ A,
      ∑ T ∈ (A.erase v).powersetCard r, F v T =
        ∑ T ∈ A.powersetCard r, if v ∉ T then F v T else 0 := by
    intro v _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase]
    tauto
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  simp [Finset.mem_sdiff]

private theorem sum_horizChild_elemVertGap_le
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {R : Finset I} {r : ℕ}
    (hbudget : S.card + r ≤ L) :
    ∑ u ∈ R, ∑ v ∈ R.erase u, elemVertGap m b (horizChild b S u v) ((R.erase u).erase v) r ≤
      ((R.card - r : ℕ) : ℝ) * elemVertGap m b S R r +
        ((r + 1 : ℕ) : ℝ) * elemVertGap m b S R (r + 1) := by
  have hstep : ∀ u ∈ R,
      ∑ v ∈ R.erase u, elemVertGap m b (horizChild b S u v) ((R.erase u).erase v) r ≤
        ∑ T ∈ (R.erase u).powersetCard r,
          (vertGapSet m b S T + vertGapSet m b S (insert u T)) := by
    intro u _
    unfold elemVertGap
    rw [sum_erase_powersetCard_swap (R.erase u) r
      (fun v T => vertGapSet m b (horizChild b S u v) T)]
    refine Finset.sum_le_sum fun T hT => ?_
    have hTsub : T ⊆ R.erase u := (Finset.mem_powersetCard.mp hT).1
    have hTcard : T.card = r := (Finset.mem_powersetCard.mp hT).2
    have huT : u ∉ T := (Finset.subset_erase.mp hTsub).2
    exact sum_horizChild_vertGapSet_le m L b hfeas (by omega) huT ((R.erase u) \ T)
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib] at hsum
  rw [sum_erase_powersetCard R r (vertGapSet m b S),
    sum_insert_powersetCard R r (vertGapSet m b S)] at hsum
  exact hsum

private theorem step_horiz_elemGap
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (k : ℕ) (hk : 1 ≤ k)
    {R : Finset I} {S : Finset (P I × P I)}
    (hS : S.card + (k + 1) ≤ L) (hcard : R.card = 2 * k + 3)
    (hih : ∀ u ∈ R, ∀ v ∈ R.erase u,
      m (horizChild b S u v) ≤
        (∑ i ∈ (R.erase u).erase v, boundary m b (horizChild b S u v) ((R.erase u).erase v) i) +
          ∑ r ∈ Finset.Icc 1 k,
            elemCoeff k r * elemVertGap m b (horizChild b S u v) ((R.erase u).erase v) r) :
    m S ≤
      (∑ i ∈ R, boundary m b S R i) +
        ∑ r ∈ Finset.Icc 1 (k + 1), elemCoeff (k + 1) r * elemVertGap m b S R r := by
  have hS1 : S.card + 1 ≤ L := by omega
  have hpivot : ∀ u ∈ R,
      m S + vertGap m b S u ≤
        (∑ i ∈ R, boundary m b S R i) +
          (∑ i ∈ R.erase u, vertGap m b S i) +
          (∑ i ∈ R.erase u, pairVertGap m b S u i) +
          (∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u) +
          (∑ i ∈ R.erase u, boundaryVertGap m b S R i u) -
          (∑ i ∈ R.erase u, boundaryVertGap m b S R u i) +
          ∑ v ∈ R.erase u, ∑ r ∈ Finset.Icc 2 k,
            elemCoeff k r * elemVertGap m b (horizChild b S u v) ((R.erase u).erase v) r := by
    intro u hu
    set A : Finset I := R.erase u
    have hchild : ∀ v ∈ A,
        m (horizChild b S u v) ≤
          vertGap m b (horizChild b S u v) u +
            vertGap m b (horizChild b S u v) v +
            (∑ i ∈ A.erase v, vertGap m b (horizChild b S u v) i) +
            (∑ i ∈ A.erase v, boundary m b (horizChild b S u v) R i) +
            ∑ r ∈ Finset.Icc 2 k,
              elemCoeff k r * elemVertGap m b (horizChild b S u v) (A.erase v) r := by
      intro v hv
      set c := horizChild b S u v
      set R' := A.erase v
      have hc : c.card ≤ L := le_trans (Finset.card_insert_le (horizArc b u v) S) hS1
      have hbase := hih u hu v hv
      have hsplit_r :
          ∑ r ∈ Finset.Icc 1 k, elemCoeff k r * elemVertGap m b c R' r =
            (∑ i ∈ R', vertGap m b c i) +
              ∑ r ∈ Finset.Icc 2 k, elemCoeff k r * elemVertGap m b c R' r := by
        have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : (1 : ℕ) ∉ Finset.Icc 2 k := by simp
        rw [hIcc, Finset.sum_insert hnot, elemCoeff_one hk, one_mul, elemVertGap_one]
      have hexpand :
          ∑ i ∈ R', boundary m b c R' i =
            (∑ i ∈ R', boundary m b c R i) +
              (∑ i ∈ R', horiz m b c i u) + ∑ i ∈ R', horiz m b c i v := by
        rw [Finset.sum_congr rfl fun i _ => boundary_erase_erase_local m b c hu hv i]
        simp only [Finset.sum_add_distrib]
      have hvnot : v ∉ R' := Finset.not_mem_erase v A
      have hunot : u ∉ R' := fun hmem => Finset.not_mem_erase u R (Finset.mem_of_mem_erase hmem)
      have hfull_uv : horiz m b c u v = m c := by
        dsimp only [c, horiz, horizChild]
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self (horizArc b u v) S)]
      have hF_c := hfeas c [] (by simpa using hc)
      have hfull_vu : horiz m b c v u = m c :=
        (hF_c.symm (v, b) (u, b)).trans hfull_uv
      have hsum_u : ∑ i ∈ R', horiz m b c i u ≤ vertGap m b c u :=
        sum_horiz_le_vertGap_local m L b hfeas hc hvnot hfull_uv
      have hsum_v : ∑ i ∈ R', horiz m b c i v ≤ vertGap m b c v :=
        sum_horiz_le_vertGap_local m L b hfeas hc hunot hfull_vu
      linarith
    have hsum_children := Finset.sum_le_sum fun v hv => hchild v hv
    simp only [Finset.sum_add_distrib] at hsum_children
    have hvg_part :
        (∑ v ∈ A, vertGap m b (horizChild b S u v) v) +
            (∑ v ∈ A, ∑ i ∈ A.erase v, vertGap m b (horizChild b S u v) i) =
          (∑ i ∈ A, vertGap m b S i) + (∑ i ∈ A, pairVertGap m b S u i) -
            ∑ i ∈ A, boundaryVertGap m b S R u i := by
      rw [sum_offdiag_swap_local A (fun v i => vertGap m b (horizChild b S u v) i),
        ← Finset.sum_add_distrib]
      have hterm : ∀ i ∈ A,
          vertGap m b (horizChild b S u i) i +
              ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i =
            vertGap m b S i + pairVertGap m b S u i - boundaryVertGap m b S R u i := by
        intro i hi
        rw [Finset.add_sum_erase A (fun v => vertGap m b (horizChild b S u v) i) hi]
        exact sum_horizChild_vertGap_eq_local m L b hfeas hS1 hu i
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hbnd_part :
        ∑ v ∈ A, ∑ i ∈ A.erase v, boundary m b (horizChild b S u v) R i ≤
          (∑ i ∈ A, boundary m b S R i) + ∑ i ∈ A, boundaryVertGap m b S R i u := by
      rw [sum_offdiag_swap_local A (fun v i => boundary m b (horizChild b S u v) R i)]
      simpa [Finset.sum_add_distrib] using
        Finset.sum_le_sum fun i _ =>
          sum_horizChild_boundary_le_local m L b hfeas hS1 R u (A.erase i) i
    have hsplit := mass_add_vertGap_eq_local m L b hfeas (S := S) (by omega) hu
    have hsumR_bnd :
        boundary m b S R u + ∑ i ∈ A, boundary m b S R i = ∑ i ∈ R, boundary m b S R i :=
      Finset.add_sum_erase R (fun i => boundary m b S R i) hu
    linarith
  have havg := Finset.sum_le_sum hpivot
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at havg
  have hcardR : (R.card : ℝ) = 2 * (k : ℝ) + 3 := by
    rw [hcard]
    push_cast
    ring
  have hsum_mass : ∑ _u ∈ R, m S = (2 * (k : ℝ) + 3) * m S := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  have hsum_bnd :
      ∑ _u ∈ R, ∑ i ∈ R, boundary m b S R i =
        (2 * (k : ℝ) + 3) * ∑ i ∈ R, boundary m b S R i := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  have hpart_vg :
      ∑ u ∈ R, ∑ i ∈ R.erase u, vertGap m b S i =
        (2 * (k : ℝ) + 2) * ∑ u ∈ R, vertGap m b S u := by
    rw [sum_offdiag_swap_local R (fun _ i => vertGap m b S i)]
    have hinner : ∀ u ∈ R,
        ∑ _i ∈ R.erase u, vertGap m b S u = (2 * (k : ℝ) + 2) * vertGap m b S u := by
      intro u hu
      have hcer : ((R.erase u).card : ℝ) = 2 * (k : ℝ) + 2 := by
        rw [Finset.card_erase_of_mem hu]
        have hnat : R.card - 1 = 2 * k + 2 := by omega
        rw [hnat]
        push_cast
        ring
      rw [Finset.sum_const, nsmul_eq_mul, hcer]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hsum_self_le :
      ∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u ≤
        2 * ∑ u ∈ R, vertGap m b S u := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ =>
      sum_horizChild_vertGap_self_le_local m L b hfeas hS1 (R.erase u) u
  have hsum_bvg_swap :
      ∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R i u =
        ∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R u i :=
    sum_offdiag_swap_local R (fun u i => boundaryVertGap m b S R i u)
  have hhigher_le :
      ∑ u ∈ R, ∑ v ∈ R.erase u, ∑ r ∈ Finset.Icc 2 k,
          elemCoeff k r * elemVertGap m b (horizChild b S u v) ((R.erase u).erase v) r ≤
        ∑ r ∈ Finset.Icc 2 k,
          elemCoeff k r *
            (((2 * k + 3 - r : ℕ) : ℝ) * elemVertGap m b S R r +
              ((r + 1 : ℕ) : ℝ) * elemVertGap m b S R (r + 1)) := by
    have hswap :
        ∑ u ∈ R, ∑ v ∈ R.erase u, ∑ r ∈ Finset.Icc 2 k,
            elemCoeff k r * elemVertGap m b (horizChild b S u v) ((R.erase u).erase v) r =
          ∑ r ∈ Finset.Icc 2 k, elemCoeff k r *
            ∑ u ∈ R, ∑ v ∈ R.erase u,
              elemVertGap m b (horizChild b S u v) ((R.erase u).erase v) r := by
      have h1 : ∀ u ∈ R,
          ∑ v ∈ R.erase u, ∑ r ∈ Finset.Icc 2 k,
              elemCoeff k r * elemVertGap m b (horizChild b S u v) ((R.erase u).erase v) r =
            ∑ r ∈ Finset.Icc 2 k, ∑ v ∈ R.erase u,
              elemCoeff k r * elemVertGap m b (horizChild b S u v) ((R.erase u).erase v) r :=
        fun u _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_le_sum fun r hr => ?_
    have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
    have hle := sum_horizChild_elemVertGap_le m L b hfeas (S := S) (R := R) (r := r) (by omega)
    rw [hcard] at hle
    exact mul_le_mul_of_nonneg_left hle (elemCoeff_nonneg k r)
  have hcombine_higher :
      2 * elemVertGap m b S R 2 +
          ∑ r ∈ Finset.Icc 2 k,
            elemCoeff k r *
              (((2 * k + 3 - r : ℕ) : ℝ) * elemVertGap m b S R r +
                ((r + 1 : ℕ) : ℝ) * elemVertGap m b S R (r + 1)) =
        (2 * (k : ℝ) + 3) *
          ∑ r ∈ Finset.Icc 2 (k + 1), elemCoeff (k + 1) r * elemVertGap m b S R r := by
    have hsplit_sum :
        ∑ r ∈ Finset.Icc 2 k,
            elemCoeff k r *
              (((2 * k + 3 - r : ℕ) : ℝ) * elemVertGap m b S R r +
                ((r + 1 : ℕ) : ℝ) * elemVertGap m b S R (r + 1)) =
          (∑ r ∈ Finset.Icc 2 k,
            ((2 * k + 3 - r : ℕ) : ℝ) * elemCoeff k r * elemVertGap m b S R r) +
          ∑ r ∈ Finset.Icc 2 k,
            ((r + 1 : ℕ) : ℝ) * elemCoeff k r * elemVertGap m b S R (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    have hpad_left :
        ∑ r ∈ Finset.Icc 2 k,
            ((2 * k + 3 - r : ℕ) : ℝ) * elemCoeff k r * elemVertGap m b S R r =
          ∑ r ∈ Finset.Icc 2 (k + 1),
            ((2 * k + 3 - r : ℕ) : ℝ) * elemCoeff k r * elemVertGap m b S R r := by
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hIcc, Finset.sum_insert hnot, elemCoeff_of_gt (Nat.lt_succ_self k)]
      ring
    have hshift_right :
        2 * elemVertGap m b S R 2 +
            ∑ r ∈ Finset.Icc 2 k,
              ((r + 1 : ℕ) : ℝ) * elemCoeff k r * elemVertGap m b S R (r + 1) =
          ∑ r ∈ Finset.Icc 2 (k + 1),
            ((r : ℕ) : ℝ) * elemCoeff k (r - 1) * elemVertGap m b S R r := by
      have hsum1 :
          ∑ r ∈ Finset.Icc 1 k,
              ((r + 1 : ℕ) : ℝ) * elemCoeff k r * elemVertGap m b S R (r + 1) =
            2 * elemVertGap m b S R 2 +
              ∑ r ∈ Finset.Icc 2 k,
                ((r + 1 : ℕ) : ℝ) * elemCoeff k r * elemVertGap m b S R (r + 1) := by
        have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : (1 : ℕ) ∉ Finset.Icc 2 k := by simp
        rw [hIcc, Finset.sum_insert hnot, elemCoeff_one hk]
        norm_num
      rw [← hsum1]
      refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_Icc] at hr ⊢
        omega
      · intro r₁ _ r₂ _ h
        dsimp at h
        omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        refine ⟨r - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
      · intro r _
        simp
    have hden_ne : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    rw [hsplit_sum, ← add_assoc, add_comm (2 * elemVertGap m b S R 2), add_assoc,
      hshift_right, hpad_left, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    have hsub : r' + 2 - 1 = r' + 1 := by omega
    rw [hsub, elemCoeff]
    field_simp [hden_ne]
    ring
  rw [hsum_mass, hsum_bnd, hpart_vg, hsum_bvg_swap, ← two_mul_elemVertGap_two m b S R] at havg
  have hIcc_top :
      ∑ r ∈ Finset.Icc 1 (k + 1), elemCoeff (k + 1) r * elemVertGap m b S R r =
        elemVertGap m b S R 1 +
          ∑ r ∈ Finset.Icc 2 (k + 1), elemCoeff (k + 1) r * elemVertGap m b S R r := by
    have hIcc : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (k + 1) := by simp
    rw [hIcc, Finset.sum_insert hnot, elemCoeff_one (by omega), one_mul]
  rw [hIcc_top, elemVertGap_one]
  have hpos : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
  exact le_of_mul_le_mul_left (by linarith) hpos

/-- Exact-budget elementary-symmetric vertical-gap bound on an odd subset `R`. -/
theorem mass_le_sum_elemGap
    (m : Finset (P I × P I) → ℝ) (L : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ L →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (k : ℕ) (R : Finset I) (S : Finset (P I × P I))
    (hS : S.card + k ≤ L) (hcard : R.card = 2 * k + 1) :
    m S ≤
      (∑ i ∈ R, boundary m b S R i) +
        ∑ r ∈ Finset.Icc 1 k, elemCoeff k r * elemVertGap m b S R r := by
  induction k generalizing R S with
  | zero =>
    have h0 := mass_le_sum_sharp m L b hfeas 0 R S (by simpa using hS) (by simpa using hcard)
    simpa [priceCoeff_zero] using h0
  | succ k ih =>
    cases k with
    | zero =>
      have h1 := mass_le_sum_sharp m L b hfeas 1 R S (by simpa using hS) (by simpa using hcard)
      have hIcc : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc, Finset.sum_singleton, elemCoeff_one le_rfl, one_mul, elemVertGap_one]
      simpa [priceCoeff_one, Finset.sum_add_distrib, add_comm] using h1
    | succ k' =>
      refine step_horiz_elemGap m L b hfeas (k' + 1) (Nat.succ_le_succ (Nat.zero_le k'))
        hS (by omega) ?_
      intro u hu v hv
      have hc : (horizChild b S u v).card + (k' + 1) ≤ L := by
        have hle := Finset.card_insert_le (horizArc b u v) S
        dsimp only [horizChild]
        omega
      have hR' : ((R.erase u).erase v).card = 2 * (k' + 1) + 1 := by
        rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, hcard]
        omega
      exact ih ((R.erase u).erase v) (horizChild b S u v) hc hR'

end ElemGapInduction

section Main

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- At signed budget `d`, the elementary symmetric vertical-gap sum plus `diagSum` is `1` or more. -/
theorem elemGap_defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤
      diagSum (baseProj m) +
        ∑ r ∈ Finset.Icc 1 d, elemCoeff d r * elemVertGap m true ∅ Finset.univ r := by
  have hmain := mass_le_sum_elemGap m d true hfeas d Finset.univ ∅
    (by simp) (by simpa [Finset.card_univ] using hcard)
  simpa [hm0, boundary, diag, diagArc, diagSum, baseProj] using hmain

/-- At signed budget `d`, the unit-weight elementary symmetric vertical-gap sum plus `diagSum` is `1` or more. -/
theorem elemGap_unit_defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤
      diagSum (baseProj m) +
        ∑ r ∈ Finset.Icc 1 d, elemVertGap m true ∅ Finset.univ r := by
  have h1 := elemGap_defect_ge_one m d hcard hm0 hfeas
  have hle :
      ∑ r ∈ Finset.Icc 1 d, elemCoeff d r * elemVertGap m true ∅ Finset.univ r ≤
        ∑ r ∈ Finset.Icc 1 d, elemVertGap m true ∅ Finset.univ r := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrd : r ≤ d := (Finset.mem_Icc.mp hr).2
    have hnn := elemVertGap_nonneg m d true hfeas (S := ∅) (R := Finset.univ) hr1 (by simp; omega)
    simpa [one_mul] using mul_le_mul_of_nonneg_right (elemCoeff_le_one d r) hnn
  linarith

/-- If all pairwise vertical gaps equal `0`, `vertGapSum + diagSum` is `1` or more at signed budget `d`. -/
theorem defect_ge_one_of_pairVertGap_zero
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hpair : ∀ u i : I, u ≠ i → pairVertGap m true ∅ u i = 0) :
    (1 : ℝ) ≤ vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have h1 := elemGap_unit_defect_ge_one m d hcard hm0 hfeas
  have hIcc : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 d := by simp
  rw [hIcc, Finset.sum_insert hnot] at h1
  have hzero : ∑ r ∈ Finset.Icc 2 d, elemVertGap m true ∅ Finset.univ r = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrd : r ≤ d := (Finset.mem_Icc.mp hr).2
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTcard : T.card = r := (Finset.mem_powersetCard.mp hT).2
    have hge : 0 ≤ vertGapSet m true ∅ T :=
      vertGapSet_nonneg m d true hfeas (S := ∅) (by simp; omega)
    rcases Finset.one_lt_card.mp (by omega : 1 < T.card) with ⟨u, hu, i, hi, hne⟩
    have hsub : ({u, i} : Finset I) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · rw [Finset.mem_singleton.mp hx']
        exact hi
    have hle : vertGapSet m true ∅ T ≤ vertGapSet m true ∅ {u, i} :=
      vertGapSet_antitone m d true hfeas hsub (by simp; omega)
    rw [vertGapSet_pair m true ∅ hne, hpair u i hne] at hle
    exact le_antisymm hle hge
  have he1 : elemVertGap m true ∅ Finset.univ 1 = vertGapSum (baseProj m) := by
    rw [elemVertGap_one]
    simp [vertGap, vertArc, vertGapSum, baseProj, hm0]
  rw [hzero, add_zero, he1] at h1
  linarith

/-- If all pairwise vertical gaps equal `0`, each cost pair with `2 * α ≤ β` satisfies the cost bound at budget `d`. -/
theorem cost_ge_of_pairVertGap_zero
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (hd : 1 ≤ d) (α β : ℝ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hpair : ∀ u i : I, u ≠ i → pairVertGap m true ∅ u i = 0)
    (hα : 0 ≤ α) (hαβ : 2 * α ≤ β) :
    (α + β) * (Fintype.card I : ℝ) + α ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * baseProj m u v := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hdef := defect_ge_one_of_pairVertGap_zero m d hd hcard hm0 hfeas hpair
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have hα_mul : α ≤ α * (vertGapSum (baseProj m) + diagSum (baseProj m)) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hdef hα
  have hgap : 0 ≤ (β - 2 * α) * vertGapSum (baseProj m) :=
    mul_nonneg (sub_nonneg.mpr hαβ) hA
  rw [PrismPrice.cost_eq α β (baseProj m) hx]
  linarith

/-- If all pairwise vertical gaps equal `0`, ordinary odd prism costs satisfy `objective_ge` at budget `d`. -/
theorem objective_ge_of_pairVertGap_zero
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hpair : ∀ u i : I, u ≠ i → pairVertGap m true ∅ u i = 0) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
  have hmain := cost_ge_of_pairVertGap_zero m d hd 1 3 hcard hm0 hfeas hpair zero_le_one (by norm_num)
  have h4 : (1 : ℝ) + 3 = 4 := by norm_num
  have hcongr :
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) + (if u.1 = v.1 then 0 else (3 : ℝ))) * baseProj m u v =
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : u.1 = v.1 <;> simp [h1, baseProj]
  rw [h4, hcongr] at hmain
  exact hmain

private theorem elemVertGap_le_choose_of_gapBounded
    (m : Finset (P I × P I) → ℝ) (K d : ℕ)
    (hgb : GapBounded m true K d) :
    ∀ r : ℕ, 1 ≤ r → r ≤ K →
      ((K : ℝ) * elemVertGap m true ∅ Finset.univ r) ≤
        ((Nat.choose K r : ℕ) : ℝ) * elemVertGap m true ∅ Finset.univ 1 := by
  intro r hr1 hrK
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp [Nat.choose_one_right]
    | succ r' =>
      have hr'1 : 1 ≤ r' + 1 := Nat.succ_le_succ (Nat.zero_le r')
      have hr'K : r' + 1 < K := by omega
      have hih := ih hr'1 (Nat.le_of_lt hr'K)
      have hstep_sum :
          ((r' + 2 : ℕ) : ℝ) * elemVertGap m true ∅ Finset.univ (r' + 2) ≤
            ((K - (r' + 1) : ℕ) : ℝ) * elemVertGap m true ∅ Finset.univ (r' + 1) := by
        have hrew :
            ((r' + 2 : ℕ) : ℝ) * elemVertGap m true ∅ Finset.univ (r' + 2) =
              ∑ T ∈ (Finset.univ : Finset I).powersetCard (r' + 1),
                ∑ i ∈ Tᶜ, vertGapSet m true ∅ (insert i T) := by
          have h1 := sum_insert_powersetCard (Finset.univ : Finset I) (r' + 1) (vertGapSet m true ∅)
          unfold elemVertGap
          rw [← h1]
          have h2 : ∀ u : I,
              ∑ T ∈ (Finset.univ.erase u).powersetCard (r' + 1),
                  vertGapSet m true ∅ (insert u T) =
                ∑ T ∈ (Finset.univ : Finset I).powersetCard (r' + 1),
                  if u ∉ T then vertGapSet m true ∅ (insert u T) else 0 := by
            intro u
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext T
            simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase,
              Finset.subset_univ, true_and]
            tauto
          rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u
          simp [Finset.mem_compl]
        rw [hrew, elemVertGap, Finset.mul_sum]
        refine Finset.sum_le_sum fun T hT => ?_
        have hTcard : T.card = r' + 1 := (Finset.mem_powersetCard.mp hT).2
        simpa [hTcard] using hgb.step_le T (by omega) (by omega)
      have hmulK :
          ((r' + 2 : ℕ) : ℝ) * ((K : ℝ) * elemVertGap m true ∅ Finset.univ (r' + 2)) ≤
            ((K - (r' + 1) : ℕ) : ℝ) * ((K : ℝ) * elemVertGap m true ∅ Finset.univ (r' + 1)) := by
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hm := mul_le_mul_of_nonneg_left hstep_sum hK0
        linarith
      have hmul2 :
          ((K - (r' + 1) : ℕ) : ℝ) * ((K : ℝ) * elemVertGap m true ∅ Finset.univ (r' + 1)) ≤
            ((K - (r' + 1) : ℕ) : ℝ) *
              (((Nat.choose K (r' + 1) : ℕ) : ℝ) * elemVertGap m true ∅ Finset.univ 1) :=
        mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg _)
      have hbinom_nat :
          (K - (r' + 1)) * Nat.choose K (r' + 1) = (r' + 2) * Nat.choose K (r' + 2) := by
        have h := Nat.choose_succ_right_eq K (r' + 1)
        linarith
      have hbinom :
          ((K - (r' + 1) : ℕ) : ℝ) * ((Nat.choose K (r' + 1) : ℕ) : ℝ) =
            ((r' + 2 : ℕ) : ℝ) * ((Nat.choose K (r' + 2) : ℕ) : ℝ) := by
        exact_mod_cast hbinom_nat
      have hpos : (0 : ℝ) < ((r' + 2 : ℕ) : ℝ) := by positivity
      have hcomb :
          ((r' + 2 : ℕ) : ℝ) * ((K : ℝ) * elemVertGap m true ∅ Finset.univ (r' + 2)) ≤
            ((r' + 2 : ℕ) : ℝ) *
              (((Nat.choose K (r' + 2) : ℕ) : ℝ) * elemVertGap m true ∅ Finset.univ 1) := by
        calc ((r' + 2 : ℕ) : ℝ) * ((K : ℝ) * elemVertGap m true ∅ Finset.univ (r' + 2))
            ≤ ((K - (r' + 1) : ℕ) : ℝ) *
                (((Nat.choose K (r' + 1) : ℕ) : ℝ) * elemVertGap m true ∅ Finset.univ 1) :=
              le_trans hmulK hmul2
          _ = (((K - (r' + 1) : ℕ) : ℝ) * ((Nat.choose K (r' + 1) : ℕ) : ℝ)) *
                elemVertGap m true ∅ Finset.univ 1 := by ring
          _ = (((r' + 2 : ℕ) : ℝ) * ((Nat.choose K (r' + 2) : ℕ) : ℝ)) *
                elemVertGap m true ∅ Finset.univ 1 := by rw [hbinom]
          _ = ((r' + 2 : ℕ) : ℝ) *
                (((Nat.choose K (r' + 2) : ℕ) : ℝ) * elemVertGap m true ∅ Finset.univ 1) := by ring
      exact le_of_mul_le_mul_left hcomb hpos

/-- For each `K ≥ 1`, a `K`-gap-bounded lift satisfies the constant-coefficient bound `(2^K - 1) / K` at budget `d`. -/
theorem boundedGap_defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d K : ℕ) (hK : 1 ≤ K)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hgb : GapBounded m true K d) :
    (1 : ℝ) ≤
      (((2 : ℝ) ^ K - 1) / (K : ℝ)) * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have h1 := elemGap_unit_defect_ge_one m d hcard hm0 hfeas
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have he1 : elemVertGap m true ∅ Finset.univ 1 = vertGapSum (baseProj m) := by
    rw [elemVertGap_one]
    simp [vertGap, vertArc, vertGapSum, baseProj, hm0]
  have hterm : ∀ r ∈ Finset.Icc 1 d,
      (K : ℝ) * elemVertGap m true ∅ Finset.univ r ≤
        ((Nat.choose K r : ℕ) : ℝ) * vertGapSum (baseProj m) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrd : r ≤ d := (Finset.mem_Icc.mp hr).2
    by_cases hrK : r ≤ K
    · rw [← he1]
      exact elemVertGap_le_choose_of_gapBounded m K d hgb r hr1 hrK
    · have hgt : K < r := by omega
      have hzero : elemVertGap m true ∅ Finset.univ r = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTcard : T.card = r := (Finset.mem_powersetCard.mp hT).2
        exact hgb.vanish_gt T (by omega) (by omega)
      rw [hzero, mul_zero, Nat.choose_eq_zero_of_lt hgt]
      simp
  have hsum_K :
      (K : ℝ) * ∑ r ∈ Finset.Icc 1 d, elemVertGap m true ∅ Finset.univ r ≤
        (∑ r ∈ Finset.Icc 1 d, ((Nat.choose K r : ℕ) : ℝ)) * vertGapSum (baseProj m) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hchoose_le :
      ∑ r ∈ Finset.Icc 1 d, ((Nat.choose K r : ℕ) : ℝ) ≤ (2 : ℝ) ^ K - 1 := by
    have hsub_le :
        ∑ r ∈ Finset.Icc 1 d, ((Nat.choose K r : ℕ) : ℝ) ≤
          ∑ r ∈ Finset.Icc 1 K, ((Nat.choose K r : ℕ) : ℝ) := by
      have hsplit :
          ∑ r ∈ Finset.Icc 1 d, ((Nat.choose K r : ℕ) : ℝ) =
            ∑ r ∈ (Finset.Icc 1 d).filter (fun r => r ≤ K), ((Nat.choose K r : ℕ) : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro r hr hnot
        have hgt : K < r := by
          simp only [Finset.mem_filter, not_and, not_le] at hnot
          exact hnot hr
        simp [Nat.choose_eq_zero_of_lt hgt]
      rw [hsplit]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => Nat.cast_nonneg _
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      exact ⟨hr.1.1, hr.2⟩
    have hfull :
        ∑ r ∈ Finset.Icc 1 K, ((Nat.choose K r : ℕ) : ℝ) = (2 : ℝ) ^ K - 1 := by
      have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
        ext r
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have h0not : (0 : ℕ) ∉ Finset.Icc 1 K := by simp
      have hnat := Nat.sum_range_choose K
      rw [hrange, Finset.sum_insert h0not, Nat.choose_zero_right] at hnat
      have hreal : (1 : ℝ) + ∑ r ∈ Finset.Icc 1 K, ((Nat.choose K r : ℕ) : ℝ) = (2 : ℝ) ^ K := by
        exact_mod_cast hnat
      linarith
    exact le_trans hsub_le (le_of_eq hfull)
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have hsum_le :
      ∑ r ∈ Finset.Icc 1 d, elemVertGap m true ∅ Finset.univ r ≤
        (((2 : ℝ) ^ K - 1) / (K : ℝ)) * vertGapSum (baseProj m) := by
    have hmul := le_trans hsum_K (mul_le_mul_of_nonneg_right hchoose_le hA)
    rw [← mul_le_mul_left hKpos]
    calc (K : ℝ) * ∑ r ∈ Finset.Icc 1 d, elemVertGap m true ∅ Finset.univ r
        ≤ ((2 : ℝ) ^ K - 1) * vertGapSum (baseProj m) := hmul
      _ = (K : ℝ) * ((((2 : ℝ) ^ K - 1) / (K : ℝ)) * vertGapSum (baseProj m)) := by
          field_simp [hKne]
  linarith

/-- For `K = 2`, a two-gap-bounded lift satisfies `(3 * d / (2 * d + 1)) * vertGapSum + diagSum ≥ 1` at budget `d`. -/
theorem boundedGap_two_sharp_defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hgb : GapBounded m true 2 d) :
    (1 : ℝ) ≤
      (3 * (d : ℝ) / (2 * (d : ℝ) + 1)) * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have h1 := elemGap_defect_ge_one m d hcard hm0 hfeas
  have he1 : elemVertGap m true ∅ Finset.univ 1 = vertGapSum (baseProj m) := by
    rw [elemVertGap_one]
    simp [vertGap, vertArc, vertGapSum, baseProj, hm0]
  cases d with
  | zero =>
    simp at h1 ⊢
    exact h1
  | succ d' =>
    cases d' with
    | zero =>
      have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := rfl
      rw [hIcc, Finset.sum_singleton, elemCoeff_one (by decide), one_mul, he1] at h1
      norm_num
      linarith
    | succ d'' =>
      set n : ℕ := d'' + 2
      have hsub_set : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 n := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        simp only [Finset.mem_Icc]
        omega
      have hsum_eq :
          ∑ r ∈ Finset.Icc 1 n, elemCoeff n r * elemVertGap m true ∅ Finset.univ r =
            ∑ r ∈ ({1, 2} : Finset ℕ), elemCoeff n r * elemVertGap m true ∅ Finset.univ r := by
        symm
        refine Finset.sum_subset hsub_set ?_
        intro r hr hnot
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
        have hrgt : 2 < r := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          omega
        have hzero : elemVertGap m true ∅ Finset.univ r = 0 := by
          refine Finset.sum_eq_zero fun T hT => ?_
          have hTcard : T.card = r := (Finset.mem_powersetCard.mp hT).2
          exact hgb.vanish_gt T (by omega) (by omega)
        rw [hzero, mul_zero]
      have hpair_sum :
          ∑ r ∈ ({1, 2} : Finset ℕ), elemCoeff n r * elemVertGap m true ∅ Finset.univ r =
            vertGapSum (baseProj m) +
              (2 * ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) * elemVertGap m true ∅ Finset.univ 2 := by
        rw [Finset.sum_pair (by decide), elemCoeff_one (by omega), elemCoeff_two (by omega),
          one_mul, he1]
      have he2 :
          (2 : ℝ) * elemVertGap m true ∅ Finset.univ 2 ≤ vertGapSum (baseProj m) := by
        have hle := elemVertGap_le_choose_of_gapBounded m 2 n hgb 2 (by decide) (by decide)
        rw [he1] at hle
        norm_num at hle
        exact hle
      have hfac_nonneg : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1) := by positivity
      have hterm2 :
          (2 * ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) * elemVertGap m true ∅ Finset.univ 2 ≤
            (((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) * vertGapSum (baseProj m) := by
        have hmul := mul_le_mul_of_nonneg_left he2 hfac_nonneg
        have hlhs :
            (((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) * ((2 : ℝ) * elemVertGap m true ∅ Finset.univ 2) =
              (2 * ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) * elemVertGap m true ∅ Finset.univ 2 := by
          ring
        linarith
      have hcoeff_id :
          (1 : ℝ) + ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1) =
            3 * (n : ℝ) / (2 * (n : ℝ) + 1) := by
        have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          simp
        rw [hsub]
        field_simp [hne]
        ring
      rw [hsum_eq, hpair_sum] at h1
      have hcomb :
          vertGapSum (baseProj m) +
              (2 * ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) * elemVertGap m true ∅ Finset.univ 2 ≤
            (3 * (n : ℝ) / (2 * (n : ℝ) + 1)) * vertGapSum (baseProj m) := by
        calc vertGapSum (baseProj m) +
                (2 * ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) * elemVertGap m true ∅ Finset.univ 2
            ≤ vertGapSum (baseProj m) +
                (((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) * vertGapSum (baseProj m) := by linarith
          _ = ((1 : ℝ) + ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) * vertGapSum (baseProj m) := by
              ring
          _ = (3 * (n : ℝ) / (2 * (n : ℝ) + 1)) * vertGapSum (baseProj m) := by rw [hcoeff_id]
      linarith

/-- For `K = 2`, a two-gap-bounded lift satisfies `(3 / 2) * vertGapSum + diagSum ≥ 1` at budget `d`. -/
theorem boundedGap_two_defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hgb : GapBounded m true 2 d) :
    (1 : ℝ) ≤ (3 / 2 : ℝ) * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have h := boundedGap_defect_ge_one m d 2 (by decide) hcard hm0 hfeas hgb
  norm_num at h
  exact h

/-- A `K`-gap-bounded lift satisfies the cost bound at signed budget `d` when `(((2^K - 1) / K) + 1) * α ≤ β`. -/
theorem cost_ge_of_gapBounded
    (m : Finset (P I × P I) → ℝ) (d K : ℕ) (hK : 1 ≤ K) (α β : ℝ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hgb : GapBounded m true K d)
    (hα : 0 ≤ α) (hαβ : ((((2 : ℝ) ^ K - 1) / (K : ℝ)) + 1) * α ≤ β) :
    (α + β) * (Fintype.card I : ℝ) + α ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * baseProj m u v := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hdef := boundedGap_defect_ge_one m d K hK hcard hm0 hfeas hgb
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have hα_mul :
      α ≤ α * ((((2 : ℝ) ^ K - 1) / (K : ℝ)) * vertGapSum (baseProj m) + diagSum (baseProj m)) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hdef hα
  have hgap :
      0 ≤ (β - ((((2 : ℝ) ^ K - 1) / (K : ℝ)) + 1) * α) * vertGapSum (baseProj m) :=
    mul_nonneg (sub_nonneg.mpr hαβ) hA
  rw [PrismPrice.cost_eq α β (baseProj m) hx]
  linarith

/-- For `α = 1` and `β = 3`, each two-gap-bounded lift satisfies `objective_ge` at exact signed budget `d`. -/
theorem objective_ge_of_gapBounded_two
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hgb : GapBounded m true 2 d) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
  have hmain := cost_ge_of_gapBounded m d 2 (by decide) 1 3 hcard hm0 hfeas hgb
    zero_le_one (by norm_num)
  have h4 : (1 : ℝ) + 3 = 4 := by norm_num
  have hcongr :
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) + (if u.1 = v.1 then 0 else (3 : ℝ))) * baseProj m u v =
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : u.1 = v.1 <;> simp [h1, baseProj]
  rw [h4, hcongr] at hmain
  exact hmain

#print axioms sum_horiz_subset_le
#print axioms eval_two_star_vert_eq_zero
#print axioms eval_three_star_eq_zero
#print axioms eval_cycle_eq_zero
#print axioms vertGapSum_le_subtour
#print axioms mass_le_sum_elemGap
#print axioms elemGap_defect_ge_one
#print axioms elemGap_unit_defect_ge_one
#print axioms defect_ge_one_of_pairVertGap_zero
#print axioms cost_ge_of_pairVertGap_zero
#print axioms objective_ge_of_pairVertGap_zero
#print axioms boundedGap_defect_ge_one
#print axioms boundedGap_two_sharp_defect_ge_one
#print axioms boundedGap_two_defect_ge_one
#print axioms cost_ge_of_gapBounded
#print axioms objective_ge_of_gapBounded_two

end Main

end PrismExactPrice
