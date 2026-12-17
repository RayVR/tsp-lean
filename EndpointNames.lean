import EndpointCount
import SelectedCutTours
import Mathlib.Order.Interval.Finset.Nat

namespace TourDecomposition
open Finset SelectedCutTours TSPRealTours

variable {V : Type*}

/-- The first d bits of a leaf address in a tree of height H. -/
def block (a : V → ℕ) (H d : ℕ) (x : V) : ℕ := a x / 2^(H-d)

/-- The side that contains z has color t. -/
def side (a : V → ℕ) (H : ℕ) (z : V) (t : Bool) (d : ℕ) (x : V) : Bool :=
  if block a H d x = block a H d z then t else !t

variable (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)

theorem prefix_div {p d : ℕ} (hp : p ≤ d) (hd : d ≤ H) (x : V) :
    block a H d x / 2^(d-p) = block a H p x := by
  simp only [block, Nat.div_div_eq_div_mul, ← pow_add, show H-d+(d-p) = H-p by omega]

private theorem prefix_agree {p d : ℕ} (hp : p ≤ d) (hd : d ≤ H) {x z : V}
    (h : block a H d x = block a H d z) : block a H p x = block a H p z := by
  rw [← prefix_div a H hp hd x, ← prefix_div a H hp hd z, h]

private theorem ancestor_side {d i : ℕ} {z : V} {t : Bool} {e : V × V}
    (hd : d ≤ H) (hi : i ≤ d)
    (h₁ : side a H z t d e.1 = false) (h₂ : side a H z t d e.2 = true) :
    (block a H i e.1 = block a H i z ∨ block a H i e.2 = block a H i z) ∧
      (block a H i e.1 ≠ block a H i e.2 →
        side a H z t i e.1 = false ∧ side a H z t i e.2 = true) := by
  cases t
  · simp [side] at h₁
    have hp := prefix_agree a H hi hd h₁
    exact ⟨.inl hp,fun h => by simp [side,hp,show block a H i e.2 ≠ block a H i z from
      fun eq => h (hp.trans eq.symm)]⟩
  · simp [side] at h₂
    have hp := prefix_agree a H hi hd h₂
    exact ⟨.inr hp,fun h => by simp [side,hp,show block a H i e.1 ≠ block a H i z from
      fun eq => h (eq.trans hp.symm)]⟩

variable [DecidableEq V]

/-- The two branches can supply the name of a crossing arc. -/
def lists (e : V × V) (d : ℕ) :=
  D d (block a H d e.1) ∪ D d (block a H d e.2)

def hits (e : V × V) :=
  (range (H+1)).filter fun d =>
    block a H d e.1 ≠ block a H d e.2 ∧
      (e.1 ∈ lists a H D e d ∨ e.2 ∈ lists a H D e d)

/-- Each arc has one name for the full tree. The first dirty level
selects an endpoint. The tail is the default name. -/
def arcName (e : V × V) : V :=
  if h : (hits a H D e).Nonempty then
    if e.1 ∈ lists a H D e ((hits a H D e).min' h) then e.1 else e.2
  else e.1

theorem name_endpoint (e : V × V) :
    arcName a H D e = e.1 ∨ arcName a H D e = e.2 := by
  unfold arcName
  split_ifs <;> simp

private theorem first_name (e : V × V) (h : (hits a H D e).Nonempty) :
    arcName a H D e ∈ lists a H D e ((hits a H D e).min' h) := by
  have hm := (mem_filter.mp (min'_mem (hits a H D e) h)).2.2
  rw [arcName, dif_pos h]
  split
  · assumption
  · exact hm.resolve_left (by assumption)

/-- Enumerate lists from each ancestor of z and each binary descent
of length q+1. An arc can use a list on the opposite branch. -/
def candidates (z : V) (q : ℕ) : Finset V :=
  (range H).biUnion fun p => (range (2^(q+1))).biUnion fun j =>
    D (p+q+1) (2^(q+1) * block a H p z + j)

private theorem descendants {p m : ℕ} (hp : p < m) (hm : m ≤ H) (z v : V)
    (hz : block a H p v = block a H p z) :
    D m (block a H m v) ⊆ candidates a H D z (m-p-1) := by
  intro x hx
  refine mem_biUnion.mpr ⟨p,mem_range.mpr (by omega),mem_biUnion.mpr ?_⟩
  refine ⟨block a H m v % 2^(m-p-1+1), mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
  rw [show p + (m-p-1) + 1 = m by omega, show m-p-1+1 = m-p by omega,
    ← hz, ← prefix_div a H hp.le hm v, Nat.div_add_mod]
  exact hx

theorem candidate_bound {K : ℕ} (hK : ∀ d j, (D d j).card ≤ K) (z : V) (q : ℕ) :
    (candidates a H D z q).card ≤ H * (2^(q+1) * K) := by
  unfold candidates
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _p ∈ range H, 2^(q+1) * K := by
      apply sum_le_sum
      intro p _
      apply card_biUnion_le.trans
      simpa using (sum_le_card_nsmul (range (2^(q+1)))
        (fun j => (D (p+q+1) (2^(q+1) * block a H p z + j)).card)
        K (fun _ _ => hK _ _))
    _ = _ := by simp

/-- A label can use a literal address or a shorter description. -/
def charge (L : ℕ) (z x : V) : ℕ :=
  (insert L ((range H).filter (fun q => x ∈ candidates a H D z q))).min'
    ⟨L,mem_insert_self ..⟩

theorem charge_direct (L : ℕ) (z x : V) : charge a H D L z x ≤ L :=
  min'_le _ _ (mem_insert_self ..)

theorem charge_count [Fintype V] {K L : ℕ} (hK : ∀ d j, (D d j).card ≤ K)
    (hn : Fintype.card V ≤ 2 ^ L) (z : V) (q : ℕ) :
    (univ.filter (fun x => charge a H D L z x = q)).card ≤ (2 * (H * K + 1)) * 2^q := by
  by_cases he : q = L
  · subst q
    refine (card_filter_le _ _).trans ?_
    rw [card_univ]
    exact hn.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hsub : univ.filter (fun x => charge a H D L z x = q) ⊆ candidates a H D z q := by
    intro x hx
    have h : q ∈ insert L ((range H).filter (fun d => x ∈ candidates a H D z d)) := by
      rw [← (mem_filter.mp hx).2]
      exact min'_mem _ _
    exact (mem_filter.mp ((mem_insert.mp h).resolve_left he)).2
  refine (card_le_card hsub).trans ((candidate_bound a H D hK z q).trans ?_)
  rw [pow_succ]
  nlinarith [Nat.zero_le (2^q)]

/-- The clean entries into the specified side of the cut at depth d. -/
def clean (z : V) (t : Bool) (r : V) (l : List V) (d : ℕ) :=
  (entries (side a H z t d) r l).filter fun e =>
    e.1 ∉ D d (block a H d z) ∧ e.2 ∉ D d (block a H d z)

/-- Each bit before the first dirty list uses one clean entry higher
on this branch. A clean arc at the current cut can use a literal name. -/
theorem charge_one (ha : ∀ x, a x < 2^H) (L : ℕ)
    (z : V) (t : Bool) (r : V) (l : List V) {d : ℕ} (hd : d ≤ H) (e : V × V)
    (he : e ∈ entries (side a H z t d) r l) :
    charge a H D L z (arcName a H D e) ≤
      (if e ∈ clean a H D z t r l d then L else 0) +
      ((range H).filter (fun i => e ∈ clean a H D z t r l i)).card := by
  by_cases hc : e ∈ clean a H D z t r l d
  · rw [if_pos hc]
    exact (charge_direct a H D L z _).trans (Nat.le_add_right ..)
  rw [if_neg hc,zero_add]
  obtain ⟨harc,h₁,h₂⟩ := mem_entries.mp he
  have branch (i : ℕ) (hi : i ≤ d) :=
    ancestor_side a H (e := e) hd hi h₁ h₂
  have hlist (i : ℕ) (hi : i ≤ d) : D i (block a H i z) ⊆ lists a H D e i := by
    rcases (branch i hi).1 with h|h
    · rw [← h]
      exact subset_union_left
    · rw [← h]
      exact subset_union_right
  have hdHit : d ∈ hits a H D e := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩
    · intro heq
      unfold side at h₁ h₂
      rw [heq,h₂] at h₁
      contradiction
    · by_contra! h
      exact hc (mem_filter.mpr ⟨he,fun hu => h.1 (hlist d le_rfl hu),
        fun hv => h.2 (hlist d le_rfl hv)⟩)
  let hn : (hits a H D e).Nonempty := ⟨d,hdHit⟩
  let m := (hits a H D e).min' hn
  have hm : m ≤ d := min'_le _ _ hdHit
  have hsep : block a H m e.1 ≠ block a H m e.2 := (mem_filter.mp (min'_mem _ hn)).2.1
  let common := (range (m+1)).filter fun i => block a H i e.1 = block a H i e.2
  have hcom : common.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    simp only [block,Nat.sub_zero,Nat.div_eq_of_lt (ha _)]
  let p := common.max' hcom
  have hpeq : block a H p e.1 = block a H p e.2 := (mem_filter.mp (max'_mem _ hcom)).2
  have hpm : p < m := by
    have h : p < m+1 := mem_range.mp (mem_filter.mp (max'_mem _ hcom)).1
    exact lt_of_le_of_ne (by omega) (fun h => hsep (h ▸ hpeq))
  have hpz : block a H p e.1 = block a H p z :=
    (branch p (by omega)).1.elim id (fun h => hpeq.trans h)
  have hnm : arcName a H D e ∈ candidates a H D z (m-p-1) := by
    have h := first_name a H D e hn
    rcases mem_union.mp h with h|h
    · exact descendants a H D hpm (hm.trans hd) z e.1 hpz h
    · exact descendants a H D hpm (hm.trans hd) z e.2 (hpeq.symm.trans hpz) h
  have hprice : charge a H D L z (arcName a H D e) ≤ m-p-1 := by
    exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),hnm⟩))
  refine hprice.trans ?_
  rw [← Nat.card_Ioo]
  apply card_le_card
  intro i hi
  obtain ⟨hpi,him⟩ := mem_Ioo.mp hi
  have hdiff : block a H i e.1 ≠ block a H i e.2 := by
    intro heq
    have : i ≤ p := le_max' common i (mem_filter.mpr ⟨mem_range.mpr (by omega),heq⟩)
    omega
  have hno : e.1 ∉ lists a H D e i ∧ e.2 ∉ lists a H D e i := by
    by_contra! h
    have : m ≤ i := min'_le (hits a H D e) i
      (mem_filter.mpr ⟨mem_range.mpr (by omega),hdiff,or_iff_not_imp_left.mpr h⟩)
    omega
  have hid : i ≤ d := by omega
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),mem_filter.mpr
    ⟨mem_entries.mpr ⟨harc,(branch i hid).2 hdiff⟩,
      fun hu => hno.1 (hlist i hid hu), fun hv => hno.2 (hlist i hid hv)⟩⟩

/-- A total bound on description length for all entries of one cut.
Each ancestor contributes at most b. Only clean entries need literals. -/
theorem total_charge (ha : ∀ x, a x < 2^H) (L : ℕ)
    (z : V) (t : Bool) (r : V) (l : List V) {b d : ℕ} (hd : d ≤ H)
    (hc : ∀ i ≤ H, (clean a H D z t r l i).card ≤ b) :
    ∑ e ∈ entries (side a H z t d) r l, charge a H D L z (arcName a H D e) ≤
      (H + L) * b := by
  let E := entries (side a H z t d) r l
  let C := clean a H D z t r l
  have hi (i : ℕ) (h : i ≤ H) : (E.filter (fun e => e ∈ C i)).card ≤ b :=
    (card_le_card (fun _ he => (mem_filter.mp he).2)).trans (hc i h)
  apply (sum_le_sum (fun e he => charge_one a H D ha L z t r l hd e he)).trans
  rw [sum_add_distrib, add_comm H, add_mul]
  apply Nat.add_le_add
  · rw [← sum_filter, sum_const, smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (hi d hd)
  · calc
      _ = ∑ e ∈ E, ∑ i ∈ range H, if e ∈ C i then 1 else (0 : ℕ) := by
        simp only [E,C,sum_boole,Nat.cast_id]
      _ ≤ _ := by
        rw [sum_comm]
        apply le_trans _ (show (∑ _i ∈ range H, b) ≤ H * b by simp)
        exact sum_le_sum (fun i h => by
          simpa only [sum_boole, Nat.cast_id] using hi i (mem_range.mp h).le)

/-- Different entries have different labels. -/
theorem names_injective (s : V → Bool) {r : V} {l : List V} (ht : IsTour r l) :
    Set.InjOn (arcName a H D) (entries s r l : Set (V × V)) := by
  intro e he f hf h
  by_contra hne
  obtain ⟨h₁,h₂,h₃,h₄⟩ := entries_disjoint ht he hf hne
  rcases name_endpoint a H D e with h'|h' <;> rcases name_endpoint a H D f with h''|h'' <;>
    rw [h',h''] at h <;> contradiction

/-- The number of slots is at most the size of the dirty list plus b. -/
theorem slot_bound {K : ℕ} (hK : ∀ i j, (D i j).card ≤ K)
    (z : V) (t : Bool) (r : V) (l : List V) (ht : IsTour r l) {b d : ℕ}
    (hc : (clean a H D z t r l d).card ≤ b) :
    (entries (side a H z t d) r l).card ≤ K+b := by
  let E := entries (side a H z t d) r l
  let B := D d (block a H d z)
  have hdirty := (dirty_entries_le (side a H z t d) ht B).trans (hK d _)
  have hsub : E ⊆ (E.filter fun e => e.1 ∈ B ∨ e.2 ∈ B) ∪ clean a H D z t r l d := by
    intro e he
    simp only [clean,mem_union,mem_filter]
    by_cases h : e.1 ∈ B ∨ e.2 ∈ B
    · exact .inl ⟨he,h⟩
    · exact .inr ⟨he,not_or.mp h⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hdirty hc))

#print axioms total_charge
#print axioms names_injective
#print axioms slot_bound
#print axioms charge_one
#print axioms name_endpoint
#print axioms candidate_bound
#print axioms charge_count

end TourDecomposition
