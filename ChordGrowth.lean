import ChordRows

/-!
# Add a vertex to the chord equations

A zero coefficient keeps the initial equations. A nonzero sum at the neighbors determines the new label.
-/

namespace RailBridge.Chords
open Finset
variable {V K : Type} [DecidableEq V] [Field K]
    {A : V → V → K} {c : V → K} {S : Finset V}

private lemma row_insert_update_zero {v : V} (hv : v ∉ S) (f : V → K) (x : V) :
    row A (insert v S) (Function.update c v 0) f x = row A S c f x := by
  unfold row
  rw [Finset.sum_insert hv, Function.update_self, mul_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Function.update_of_ne (by rintro rfl; exact hv hu)]

theorem Resolves.insert (h : Resolves A S c) {v : V} (hv : v ∉ S)
    (hneq : (∑ w ∈ S, A v w * c w) ≠ 0) :
    Resolves A (insert v S) (Function.update c v 0) := by
  intro f hf
  have hfS : ∀ x ∈ S, row A S c f x = 0 := fun x hx => by
    rw [← row_insert_update_zero hv]
    exact hf x (mem_insert_of_mem hx)
  have hS : ∀ u ∈ S, ∀ w ∈ S, f u = f w := h f hfS
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hneq (by simp)
  obtain ⟨r, hr⟩ := hne
  have hrowv : (∑ w ∈ S, A v w * c w) * (f r - f v) = 0 := by
    rw [Finset.sum_mul]
    calc
      ∑ w ∈ S, A v w * c w * (f r - f v)
          = ∑ w ∈ S, A v w * c w * (f w - f v) :=
            Finset.sum_congr rfl fun w hw => by rw [hS w hw r hr]
      _ = row A S c f v := rfl
      _ = 0 := by rw [← row_insert_update_zero hv]; exact hf v (mem_insert_self v S)
  have hfv : f v = f r := (sub_eq_zero.mp ((mul_eq_zero.mp hrowv).resolve_left hneq)).symm
  have hall : ∀ x ∈ Insert.insert v S, f x = f r := fun x hx =>
    (mem_insert.mp hx).elim (fun hxv => hxv ▸ hfv) (fun hxS => hS x hxS r hr)
  intro u hu w hw
  exact (hall u hu).trans (hall w hw).symm

#print axioms Resolves.insert

private theorem rows_support (A : V → V → K) (S : Finset V) (u r : V)
    (f : V → K) (v : V) (h : v ∉ (neighbors A S u).erase r) :
    changeAt A S u r f v = 0 := by
  change (if v ∈ S.erase r then A v u * (f u - f v) else 0) = 0
  split
  next hv =>
    by_cases he : v = u
    · simp [he]
    have hz : A v u = 0 := by
      by_contra ha
      exact h (mem_erase.mpr ⟨(mem_erase.mp hv).1,
        by simpa [neighbors] using And.intro (mem_erase.mp hv).2 (And.intro he ha)⟩)
    rw [hz, zero_mul]
  · rfl

private theorem Resolves.addZero (hs : Resolves A S c) {v : V} (hv : v ∉ S)
    (hn : ∃ w ∈ S, c w ≠ 0) (he : (∑ w ∈ S, A v w * c w) ≠ 0) :
    ∃ b, Resolves A (Insert.insert v S) b ∧ ∃ w ∈ Insert.insert v S, b w ≠ 0 := by
  obtain ⟨w, hw, hcw⟩ := hn
  exact ⟨Function.update c v 0, hs.insert hv he, w, mem_insert_of_mem hw, by
    rw [Function.update_of_ne (show w ≠ v by rintro rfl; exact hv hw)]
    exact hcw⟩

/-- Change one coefficient to give the new row a nonzero sum.
At most two nonzero changes can decrease the rank of the initial rows. -/
theorem Resolves.grow [Fintype V] [Fintype K] (hk : Fintype.card K = 4)
    (ha : ∀ u v, A u v = A v u) (hs : Resolves A S c) (hn : ∃ w ∈ S, c w ≠ 0)
    {v u : V} (hv : v ∉ S) (hu : u ∈ S) (he : A v u ≠ 0)
    (hdeg : (neighbors A S u).card ≤ 3) :
    ∃ b, Resolves A (Insert.insert v S) b ∧ ∃ w ∈ Insert.insert v S, b w ≠ 0 := by
  by_cases hz : (∑ w ∈ S, A v w * c w) = 0
  · have hex : ∃ w ∈ S, w ≠ u ∧ c w ≠ 0 := by
      by_contra! h
      rw [sum_eq_single_of_mem u hu (fun w hw e => by rw [h w hw e, mul_zero])] at hz
      obtain ⟨w, hw, hc⟩ := hn
      obtain rfl : w = u := by by_contra e; exact hc (h w hw e)
      exact mul_ne_zero he hc hz
    obtain ⟨r, hr, hc⟩ := hs.neighbor ha hu hex
    obtain ⟨hrS, hru, -⟩ : r ∈ S ∧ r ≠ u ∧ A r u ≠ 0 := by simpa [neighbors] using hr
    have hsize : ((neighbors A S u).erase r).card + 1 < Fintype.card K := by
      rw [card_erase_of_mem hr, hk]
      omega
    obtain ⟨b, hb, hi⟩ := few_rows _ _ (hs.fixed ha hrS hc) _
      (rows_support A S u r) hsize
    rw [← fixedRows_add hu] at hi
    apply (fixedRows.resolves hi).addZero hv
    · exact ⟨r, hrS, by rwa [Function.update_of_ne hru]⟩
    rw [← sub_zero (∑ w ∈ S, A v w * Function.update c u (c u + b) w), ← hz,
      ← sum_sub_distrib, sum_eq_single_of_mem u hu]
    · rw [Function.update_self, mul_add, add_sub_cancel_left, hz]
      exact mul_ne_zero he hb
    intro w _ hwu
    rw [Function.update_of_ne hwu, sub_self]
  exact hs.addZero hv hn hz

def off (A : V → V → K) (v i : V) : K := if i = v then 0 else A v i

/-- Local complementation in the binary field. Diagonal entries do not enter the rows. -/
def flipAt (A : V → V → K) (v i j : V) : K := A i j + off A v i * off A v j

private theorem flip_row (ha : ∀ i j, A i j = A j i) {v : V} (hv : v ∈ S)
    (c f : V → K) (i : V) :
    row (flipAt A v) S (Function.update c v (c v - ∑ j ∈ S, off A v j * c j)) f i =
    row A S c f i + off A v i * row A S c f v := by
  let d := ∑ j ∈ S, off A v j * c j
  have he :
      row (flipAt A v) S (Function.update c v (c v - d)) f i =
        row (flipAt A v) S c f i - off A v i * d * (f v - f i) := by
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    unfold row
    rw [← sum_sub_distrib, sum_eq_single_of_mem v hv]
    · rw [Function.update_self]
      by_cases hi : i = v
      · simp [hi]
      simp only [flipAt, off, if_true, if_neg hi, ha i v]
      ring
    intro j _ hj
    rw [Function.update_of_ne hj, sub_self]
  rw [he]
  unfold row d
  rw [mul_sum, sum_mul, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = v
  · simp [hj, flipAt, off]
  simp only [flipAt, off, if_neg hj]
  ring

theorem Resolves.flip (hs : Resolves A S c) (ha : ∀ i j, A i j = A j i)
    (hn : ∃ w ∈ S, c w ≠ 0) {v : V} (hv : v ∈ S) :
    ∃ b, Resolves (flipAt A v) S b ∧ ∃ w ∈ S, b w ≠ 0 := by
  refine ⟨Function.update c v (c v - ∑ j ∈ S, off A v j * c j), ?_, ?_⟩
  · intro f hf
    apply hs f
    have hz := hf v hv
    rw [flip_row ha hv] at hz
    simp [off] at hz
    intro i hi
    have h := hf i hi
    rwa [flip_row ha hv, hz, mul_zero, add_zero] at h
  · by_cases ex : ∃ w ∈ S, w ≠ v ∧ c w ≠ 0
    · obtain ⟨w, hw, he, hc⟩ := ex
      exact ⟨w, hw, by rwa [Function.update_of_ne he]⟩
    push_neg at ex
    have hz : (∑ j ∈ S, off A v j * c j) = 0 := by
      exact sum_eq_zero fun j hj => by
        by_cases e : j = v
        · simp [off, e]
        rw [ex j hj e, mul_zero]
    obtain ⟨w, hw, hc⟩ := hn
    have he : w = v := by by_contra h; exact hc (ex w hw h)
    exact ⟨v, hv, by simpa [hz, he] using hc⟩

/-- Add a chord at a neighbor with at most three previous neighbors.
Local complementation can change the chord diagram between additions. -/
inductive Buildable : (V → V → K) → Finset V → Prop
  | start {A} (v : V) : Buildable A {v}
  | add {A S} {v u : V} (h : Buildable A S)
      (hv : v ∉ S) (hu : u ∈ S) (he : A v u ≠ 0)
      (hdeg : (neighbors A S u).card ≤ 3) : Buildable A (insert v S)
  | flip {A S} {v : V} (h : Buildable A S) (hv : v ∈ S) : Buildable (flipAt A v) S

theorem Buildable.resolves [Fintype V] [Fintype K] (hk : Fintype.card K = 4)
    (h : Buildable A S) (ha : ∀ u v, A u v = A v u) :
    ∃ b, Resolves A S b ∧ ∃ w ∈ S, b w ≠ 0 := by
  induction h with
  | start v =>
    exact ⟨fun _ => 1, fun _ _ x hx y hy => by rw [mem_singleton.mp hx, mem_singleton.mp hy],
      v, mem_singleton_self v, one_ne_zero⟩
  | add h hv hu he hdeg ih =>
    obtain ⟨b, hb, hn⟩ := ih ha
    exact hb.grow hk ha hn hv hu he hdeg
  | @flip A S v h hv ih =>
    have hsym : ∀ i j, A i j = A j i := by
      intro i j
      have he := ha i j
      rw [flipAt, flipAt, mul_comm (off A v j)] at he
      exact add_right_cancel he
    obtain ⟨b, hb, hn⟩ := ih hsym
    exact hb.flip hsym hn hv

theorem Buildable.map {L : Type} [Field L] (φ : K →+* L) (h : Buildable A S) :
    Buildable (fun i j => φ (A i j)) S := by
  induction h with
  | start => exact .start _
  | add h hv hu he hdeg ih =>
    refine ih.add hv hu ((map_ne_zero φ).mpr he) ?_
    apply le_trans _ hdeg
    apply card_le_card
    intro w hw
    simp only [neighbors, mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.1, (map_ne_zero φ).mp hw.2.2⟩
  | @flip A S v h hv ih =>
    have he : (fun i j => φ (flipAt A v i j)) = flipAt (fun i j => φ (A i j)) v := by
      funext i j
      simp [flipAt, off, apply_ite φ]
    rw [he]
    exact ih.flip hv

private lemma card_neighbors_le_three {T : Finset V} {v u : V}
    (hTS : T ⊆ S) (hvS : v ∈ S) (hvT : v ∉ T) (huT : u ∈ T)
    (hvu : A v u ≠ 0) (hdeg : (neighbors A S u).card ≤ 4) :
    (neighbors A T u).card ≤ 3 := by
  have hnot : v ∉ neighbors A T u := by simp [neighbors, hvT]
  have hsub : insert v (neighbors A T u) ⊆ neighbors A S u := by
    intro z hz
    simp only [neighbors, mem_insert, mem_filter] at hz ⊢
    rcases hz with rfl | ⟨hzT, hzu, hA⟩
    · exact ⟨hvS, fun h => hvT (h ▸ huT), hvu⟩
    · exact ⟨hTS hzT, hzu, hA⟩
  linarith [card_insert_of_not_mem hnot, card_le_card hsub]

theorem Buildable.of_degree
    (hconn : ∀ T : Finset V, T.Nonempty → T ⊂ S → ∃ v ∈ S, v ∉ T ∧ ∃ u ∈ T, A v u ≠ 0)
    (hdeg : ∀ u ∈ S, (neighbors A S u).card ≤ 4) (hne : S.Nonempty) :
    Buildable A S := by
  classical
  let good := S.powerset.filter fun T => T.Nonempty ∧ Buildable A T
  have hgood : good.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      singleton_nonempty x, .start x⟩⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image good card hgood
  obtain ⟨hTS, ht, h⟩ := mem_filter.mp hT
  rw [mem_powerset] at hTS
  by_cases hEq : T = S
  · exact hEq ▸ h
  obtain ⟨v, hvS, hvT, u, huT, hvu⟩ := hconn T ht (hTS.ssubset_of_ne hEq)
  have hb := h.add hvT huT hvu (card_neighbors_le_three hTS hvS hvT huT hvu (hdeg u (hTS huT)))
  have hle := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvS hTS),
    insert_nonempty _ _, hb⟩)
  linarith [card_insert_of_not_mem hvT]

#print axioms Buildable.resolves
#print axioms Buildable.of_degree

end RailBridge.Chords
