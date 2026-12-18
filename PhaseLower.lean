import PairedPrices
import SupportClosure

/-!
# Lower bounds for integer distances with even triangle perimeters

Select different zero-distance classes of one parity.
Charge each cut at its boundary. A distance to a remote point,
truncated one unit before these classes, gives an additional charge.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    {d : V → V → ℕ} {p : V → Bool}

theorem SubtourFeasible.twice_distance (hx : SubtourFeasible x)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c) (a b : V) :
    2 * (d a b : ℝ) ≤ objective (fun i j => (d i j : ℝ)) x := by
  have h := hx.span (fun i => (d a i : ℝ)) a b
  simp only [hd, Nat.cast_zero, sub_zero] at h
  refine h.trans (HalfCuts.objective_mono hx ?_)
  intro i j
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> norm_cast
  · rw [add_comm, hs i j]
    exact ht _ _ _
  · rw [add_comm]
    exact ht _ _ _

private theorem truncated_bound (u v r h i j : ℕ)
    (hu : u ≤ v + h) (hv : v ≤ u + h) (hh : 0 < h)
    (hi : i ≤ 1) (hj : j ≤ 1) (he : 0 < i → 0 < j → 2 ≤ h)
    (h1 : 0 < i → r = 0 ∨ r < u) (h2 : 0 < j → r = 0 ∨ r < v) :
    |((min u r : ℕ) : ℝ) - ((min v r : ℕ) : ℝ)| + ((i + j : ℕ) : ℝ) ≤ (h : ℝ) := by
  rw [← le_sub_iff_add_le, abs_sub_le_iff]
  have hs : i + j ≤ h := by
    by_cases h' : 0 < i ∧ 0 < j
    · have := he h'.1 h'.2
      omega
    omega
  rw [← Nat.cast_sub hs]
  constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega

/-- If the marked classes all have distance more than r, their cuts and the radius add. -/
theorem SubtourFeasible.phase_price (hx : SubtourFeasible x)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (A : Finset V) (ha : 2 ≤ A.card)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 0 < d a b)
    (q : Bool) (hq : ∀ a ∈ A, p a = q) (s : V) (r : ℕ)
    (hr : ∀ i ∈ A, r = 0 ∨ r < d s i) :
    2 * ((r : ℝ) + A.card) ≤ objective (fun a b => (d a b : ℝ)) x := by
  classical
  let Z (i : V) := univ.filter fun a => d i a = 0
  let z (i : V) := min (d s i) r
  let f (i j : V) := |(z i : ℝ) - (z j : ℝ)|
  let g (i j : V) := ∑ a ∈ A, delta (Z a) i j
  have hm (a i : V) : i ∈ Z a ↔ d a i = 0 := by simp [Z]
  have hz (i j : V) (h : d i j = 0) (a : V) : d a i = d a j := by
    have h1 := ht a i j
    have h2 := ht a j i
    rw [hs j i] at h2
    omega
  have lower : 2 * (r : ℝ) ≤ objective f x := by
    obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < A.card by omega)
    have hza : z a = r := min_eq_right (by rcases hr a ha' with h|h <;> omega)
    have h := hx.span (fun i => (z i : ℝ)) s a
    have hzs : z s = 0 := by simp [z,hd]
    simpa only [hza,hzs,Nat.cast_zero,sub_zero] using h
  have higher : 2 * (A.card : ℝ) ≤ objective g x := by
    dsimp only [g]
    rw [objective_sum x A (fun a => delta (Z a)),mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun a h => ?_
    rw [objective_delta hx.symm]
    refine hx.subtour _ ⟨a,(hm _ _).mpr (hd _)⟩ ?_
    obtain ⟨b,hb,hba⟩ := exists_mem_ne (show 1 < A.card from ha) a
    intro he
    exact (hsep a h b hb hba.symm).ne' ((hm _ _).mp (by rw [he]; exact mem_univ b))
  rw [mul_add]
  refine (add_le_add lower higher).trans ?_
  rw [← objective_add]
  apply HalfCuts.objective_mono hx
  intro i j
  by_cases h : d i j = 0
  · simp [g,f,z,h,hz i j h,delta,hm]
  let B (a : V) := A.filter fun b => d b a = 0
  have h1 (a : V) : (B a).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro b hb c hc
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨hc,hc'⟩ := mem_filter.mp hc
    by_contra hbc
    have h2 := ht b a c
    rw [hs a c] at h2
    have := hsep b hb c hc hbc
    omega
  have hf (a : V) (hba : 0 < (B a).card) : p a = q ∧ (r = 0 ∨ r < d s a) := by
    obtain ⟨b,hb⟩ := card_pos.mp hba
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have hph := hp b a
    rw [hb', hq b hb] at hph
    split at hph
    · rw [← hz b a hb' s]
      exact ⟨by symm; assumption,hr b hb⟩
    · contradiction
  have h2 (hi : 0 < (B i).card) (hj : 0 < (B j).card) : 2 ≤ d i j := by
    have hh := hp i j
    rw [if_pos ((hf i hi).1.trans (hf j hj).1.symm)] at hh
    omega
  have hb : g i j ≤ (((B i).card + (B j).card : ℕ) : ℝ) := by
    simp only [g,B,Nat.cast_add,← sum_boole,← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    by_cases hi : d a i = 0 <;> by_cases hj : d a j = 0 <;>
      simp [delta,hm,hi,hj]
  refine (add_le_add (le_refl _) hb).trans ?_
  exact truncated_bound (d s i) (d s j) r (d i j) _ _
    (by rw [hs i j]; exact ht _ _ _) (ht _ _ _) (Nat.pos_of_ne_zero h)
    (h1 _) (h1 _) h2 (fun h => (hf _ h).2) (fun h => (hf _ h).2)

/-- Below eight units the forbidden distance-three pairs are a matching
on the zero-distance classes. -/
theorem SubtourFeasible.far_pair (hx : SubtourFeasible x)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hf : objective (fun a b => (d a b : ℝ)) x < 8)
    (a b c : V) (hb : d a b = 3) (hc : d a c = 3) : d b c = 0 := by
  by_contra hn
  have hne : b ≠ c := by
    rintro rfl
    exact hn (hd _)
  have hpc : p c = p b := by
    have h1 := hp a b
    have h2 := hp a c
    rw [hb] at h1
    rw [hc] at h2
    revert h1 h2
    cases p a <;> cases p b <;> cases p c <;> decide
  have hcard : ({b,c} : Finset V).card = 2 := by simp [hne]
  have h := hx.phase_price hs hd ht hp {b,c} hcard.ge (by
    intro i hi j hj hij
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | contradiction | exact Nat.pos_of_ne_zero hn |
        rw [hs]; exact Nat.pos_of_ne_zero hn) (p b) (by simp [hpc]) a 2 (by simp [hb,hc])
  rw [hcard] at h
  have := h.trans_lt hf
  norm_num at this

/-- Two short integer bounds control the representative walk. -/
theorem SubtourFeasible.phase_bounds (hx : SubtourFeasible x)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1) (a : V)
    (hf : objective (fun i j => (d i j : ℝ)) x < 8) :
    ∃ t : ℕ, t ≤ 3 ∧ 2 * (t : ℝ) ≤ objective (fun i j => (d i j : ℝ)) x ∧
      (∀ i j, d i j ≤ t) ∧
      (∀ q : Bool, ∀ A : Finset V, (∀ i ∈ A, p i = q) →
        (∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 < d i j) → 2 ≤ A.card → A.card ≤ t) := by
  let F := objective (fun i j => (d i j : ℝ)) x
  have h := hx.twice_distance hs hd ht a a
  rw [hd,Nat.cast_zero,mul_zero] at h
  have hF : 0 ≤ F := h
  have hpos : 0 ≤ F / 2 := by positivity
  have hl (n : ℕ) (hn : 2 * (n : ℝ) ≤ F) : n ≤ ⌊F / 2⌋₊ :=
    Nat.le_floor (by linarith)
  have hb := Nat.floor_le hpos
  have hbound : ⌊F / 2⌋₊ < 4 := by
    have hf' : F < 8 := hf
    exact_mod_cast (show (⌊F / 2⌋₊ : ℝ) < 4 by linarith)
  refine ⟨⌊F / 2⌋₊,Nat.le_of_lt_succ hbound,?_,fun i j =>
    hl _ (hx.twice_distance hs hd ht i j),?_⟩
  · change _ ≤ F
    linarith
  intro q A hq hsep ha
  apply hl
  simpa using hx.phase_price hs hd ht hp A ha hsep q hq a 0 (by simp)

#print axioms SubtourFeasible.phase_price
#print axioms SubtourFeasible.far_pair
#print axioms SubtourFeasible.phase_bounds
end
end FractionalCuts
