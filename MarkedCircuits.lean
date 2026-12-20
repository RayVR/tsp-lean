import CircuitOffsets

/-!
# Three weights with sum zero

At most three points have nonzero weights with sum zero.
If `f` and `g` have sum `0` with weights `w`, then `f * g` has sum `d * β f * β g` with `d ≠ 0`.
If `β f = 0`, then `f` has the same value at all these points.
-/

namespace RailBridge.Chords
open Finset
variable {W K : Type} [Field K]

private lemma const_of_card_le_two {S : Finset W} {w : W → K} (hs : S.card ≤ 2)
    (hw0 : ∀ v ∈ S, w v ≠ 0) (hw : (∑ v ∈ S, w v) = 0) :
    ∀ f : W → K, (∑ v ∈ S, w v * f v) = 0 → ∀ v ∈ S, ∀ u ∈ S, f v = f u := by
  classical
  intro f hf v hv u hu
  by_cases hvu : v = u
  · exact congrArg f hvu
  · have hsub : ({v, u} : Finset W) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hS : ({v, u} : Finset W) = S :=
      eq_of_subset_of_card_le hsub (by rw [card_pair hvu]; exact hs)
    rw [← hS, sum_pair hvu] at hw hf
    have hmul : w v * (f v - f u) = 0 := by
      linear_combination hf - f u * hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hw0 v hv))

private lemma card_three_identity {x y z : W} {w : W → K}
    (hwz : w z ≠ 0) (hw : w x + w y + w z = 0)
    (f g : W → K)
    (hf : w x * f x + w y * f y + w z * f z = 0)
    (hg : w x * g x + w y * g y + w z * g z = 0) :
    w x * (f x * g x) + w y * (f y * g y) + w z * (f z * g z) =
      -(w x * w y) / w z * (f x - f y) * (g x - g y) := by
  field_simp [hwz]
  linear_combination
    (w x * f x * g x + w y * f y * g y) * hw +
    (w z * g z) * hf -
    (w x * f x + w y * f y) * hg

theorem three_weights (S : Finset W) (w : W → K) (hS_card : S.card ≤ 3)
    (hS_nz : ∀ v ∈ S, w v ≠ 0) (hS_w : (∑ v ∈ S, w v) = 0) :
    ∃ (β : (W → K) → K) (d : K), d ≠ 0 ∧ (S.card ≤ 2 → ∀ f, β f = 0) ∧
      (∀ f g : W → K, (∑ v ∈ S, w v * f v) = 0 → (∑ v ∈ S, w v * g v) = 0 →
        (∑ v ∈ S, w v * (f v * g v)) = d * β f * β g) ∧
      (∀ f : W → K, (∑ v ∈ S, w v * f v) = 0 → β f = 0 →
        ∀ v ∈ S, ∀ u ∈ S, f v = f u) := by
  classical
  by_cases hle : S.card ≤ 2
  · have hconst := const_of_card_le_two hle hS_nz hS_w
    refine ⟨fun _ => 0, 1, one_ne_zero, fun _ _ => rfl, ?_, ?_⟩
    · intro f g hf hg
      rcases S.eq_empty_or_nonempty with hEmp | ⟨v₀, hv₀⟩
      · simp [hEmp]
      · have hfg : (∑ v ∈ S, w v * (f v * g v)) = (∑ v ∈ S, w v) * (f v₀ * g v₀) := by
          rw [sum_mul]
          refine sum_congr rfl fun v hv => ?_
          rw [hconst f hf v hv v₀ hv₀, hconst g hg v hv v₀ hv₀]
        simp [hfg, hS_w]
    · exact fun f hf _ => hconst f hf
  · have hcard : S.card = 3 := by omega
    obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp hcard
    have hxS : x ∈ S := by simp [hS]
    have hyS : y ∈ S := by simp [hS]
    have hzS : z ∈ S := by simp [hS]
    have hwx : w x ≠ 0 := hS_nz x hxS
    have hwy : w y ≠ 0 := hS_nz y hyS
    have hwz : w z ≠ 0 := hS_nz z hzS
    have hsum_eq : ∀ F : W → K, (∑ v ∈ S, F v) = F x + F y + F z := fun F => by
      rw [hS, sum_insert (by simp [hxy, hxz]), sum_pair hyz, ← add_assoc]
    have hw3 : w x + w y + w z = 0 := by
      simpa only [hsum_eq] using hS_w
    refine ⟨fun f => f x - f y, -(w x * w y) / w z, ?_, fun h => (hle h).elim, ?_, ?_⟩
    · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hwx hwy)) hwz
    · intro f g hf hg
      rw [hsum_eq] at hf hg ⊢
      exact card_three_identity hwz hw3 f g hf hg
    · intro f hf hβ v hv u hu
      rw [hsum_eq] at hf
      have hxy_f : f x = f y := sub_eq_zero.mp hβ
      have hmul : w z * (f z - f y) = 0 := by
        linear_combination hf - f y * hw3 - w x * hβ
      have hzy_f : f z = f y := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hwz)
      have hval : ∀ t ∈ S, f t = f y := by
        intro t htS
        rw [hS] at htS
        simp only [mem_insert, mem_singleton] at htS
        rcases htS with rfl | rfl | rfl
        · exact hxy_f
        · rfl
        · exact hzy_f
      exact (hval v hv).trans (hval u hu).symm

#print axioms three_weights

end RailBridge.Chords

/-!
# Simultaneous choices from two values

For each index, a state has a value and a scalar.
A bilinear identity permits a choice of values that forces all the scalars to vanish.
-/

namespace RailBridge.Chords
open Finset

variable {I K W : Type} [Field K]

theorem select_zero (T : Finset I) (a b d : I → K) (val β : W → I → K)
    (hd : ∀ i, d i ≠ 0) (P : W → Prop)
    (hfix : ∀ i, a i = b i → ∀ w, P w → β w i = 0)
    (h : ∀ x, P x → ∀ y, P y →
      (∑ i ∈ T, (val x i - val y i) * (d i * β x i * β y i)) = 0) :
    ∃ c : I → K, (∀ i, c i = a i ∨ c i = b i) ∧
      ∀ w, P w → (∀ i ∈ T, val w i = c i) → ∀ i ∈ T, β w i = 0 := by
  classical
  induction T using Finset.induction_on generalizing P with
  | empty => exact ⟨a, fun _ => .inl rfl, by simp⟩
  | @insert j T hj ih =>
    have hchoice : ∃ t, (t = a j ∨ t = b j) ∧
        ∀ w, P w → val w j = t → (∀ i ∈ T, β w i = 0) → β w j = 0 := by
      by_cases ha : ∀ w, P w → val w j = a j → (∀ i ∈ T, β w i = 0) → β w j = 0
      · exact ⟨a j, .inl rfl, ha⟩
      push_neg at ha
      obtain ⟨x, hx, hxa, hz, hnx⟩ := ha
      have hab : a j ≠ b j := fun he => hnx (hfix j he x hx)
      refine ⟨b j, .inr rfl, ?_⟩
      intro y hy hyb _
      have he := h x hx y hy
      rw [sum_insert hj, sum_eq_zero (fun i hi => by rw [hz i hi, mul_zero, zero_mul, mul_zero]),
        add_zero, hxa, hyb] at he
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab))).resolve_left
        (mul_ne_zero (hd j) hnx)
    obtain ⟨t, ht, hzero⟩ := hchoice
    obtain ⟨c, hc, hkill⟩ := ih (fun w => P w ∧ val w j = t)
      (fun i hi w hw => hfix i hi w hw.1) (by
        rintro x ⟨hx, hxj⟩ y ⟨hy, hyj⟩
        have he := h x hx y hy
        rwa [sum_insert hj, hxj, hyj, sub_self, zero_mul, zero_add] at he)
    refine ⟨Function.update c j t, ?_, ?_⟩
    · intro i
      by_cases e : i = j
      · subst i
        rw [Function.update_self]
        exact ht
      rw [Function.update_of_ne e]
      exact hc i
    intro w hw hval i hi
    have hv : val w j = t := by simpa using hval j (mem_insert_self _ _)
    have hz := hkill w ⟨hw, hv⟩ fun k hk => by
      have hkj : k ≠ j := by rintro rfl; exact hj hk
      simpa only [Function.update_of_ne hkj] using hval k (mem_insert_of_mem hk)
    rcases mem_insert.mp hi with rfl | hi
    · exact hzero w hw hv hz
    · exact hz _ hi

#print axioms select_zero

end RailBridge.Chords

namespace RailBridge.Chords
open Finset
variable {V I K : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Field K] [CharP K 2] {R : Equiv.Perm (V × Bool)}
    {tag : V × Bool → I} {p : V × Bool → K} {s : V → K} {a b : I → K} {f h : V → K}

omit [DecidableEq V] in
/-- Select the offsets for all solutions of the edge equations. -/
theorem marked_choice (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (hopt : ∀ i, a i ≠ b i ↔ (marks tag s i).card = 3) :
    ∃ c : I → K, (∀ i, c i = a i ∨ c i = b i) ∧
      ∀ f h : V → K, Fits R tag p c f h →
        ∀ i, (marks tag s i).card ≤ 3 → ∀ e ∈ marks tag s i, ∀ d ∈ marks tag s i, f e.1 = f d.1 := by
  let w (e : V × Bool) := s e.1
  classical
  let T (i : I) := if (marks tag s i).card ≤ 3 then marks tag s i else ∅
  have hs (i : I) : (T i).card ≤ 3 := by
    unfold T
    split <;> simp_all only [card_empty, Nat.zero_le]
  have hn (i : I) : ∀ e ∈ T i, w e ≠ 0 := by
    intro e he
    unfold T at he
    split at he
    · exact (mem_marks.mp he).2
    · simp at he
  have hw (i : I) : (∑ e ∈ T i, w e) = 0 := by
    have he := portSum_one ht hp i
    rw [portSum_marks] at he
    unfold T
    split
    · simpa only [w, mul_one] using he
    · simp
  choose β d hd hfix hr he using fun i => three_weights _ w (hs i) (hn i) (hw i)
  have hle (i : I) (hi : a i = b i) : (T i).card ≤ 2 := by
    have hz : (marks tag s i).card ≠ 3 := fun h => (hopt i).mpr h hi
    unfold T
    split
    · omega
    · simp
  let W := (I → K) × (V → K) × (V → K)
  let P (x : W) := Fits R tag p x.1 x.2.1 x.2.2 ∧ ∀ i, x.1 i = a i ∨ x.1 i = b i
  let B (x : W) (i : I) := β i (fun e => x.2.1 e.1)
  have hz {x : W} (hx : P x) (i : I) :
      (∑ e ∈ T i, w e * x.2.1 e.1) = 0 := by
    unfold T
    split
    · exact (portSum_marks _ _ _ _).symm.trans (Fits.portSum_zero ht hp hx.1 i)
    · simp
  have horth (x : W) (hx : P x) (y : W) (hy : P y) :
      (∑ i, (x.1 i - y.1 i) * (d i * B x i * B y i)) = 0 := by
    rw [← Fits.orthogonal ht hp hx.1 hy.1]
    refine sum_congr rfl fun i _ => ?_
    unfold B
    by_cases hi : (marks tag s i).card ≤ 3
    · rw [portSum_marks, ← hr i (fun e => x.2.1 e.1) (fun e => y.2.1 e.1) (hz hx i) (hz hy i)]
      simp [T, hi, w]
    · have heq : a i = b i := by by_contra h; exact hi ((hopt i).mp h).le
      have hxy : x.1 i = y.1 i := by
        have xeq := hx.2 i
        have yeq := hy.2 i
        rw [heq, or_self] at xeq yeq
        exact xeq.trans yeq.symm
      simp [hxy]
  obtain ⟨c, hc, hkill⟩ := select_zero univ a b d Prod.fst B hd P
    (fun i hi x _ => hfix i (hle i hi) _) horth
  refine ⟨c, hc, ?_⟩
  intro f h ha i hi
  have hwc : P (c,f,h) := ⟨ha, hc⟩
  have hcon := he i (fun e => f e.1) (hz hwc i)
    (hkill (c,f,h) hwc (fun _ _ => rfl) _ (mem_univ i))
  simpa only [T, if_pos hi] using hcon

#print axioms marked_choice

open TSPRealTours FractionalCuts

/-- Only circuits with at most three marked visits must connect the marks.
All circuits can have arbitrary length. -/
theorem marked_tours [Nontrivial V] [Fintype K] [Algebra (ZMod 2) K]
    (hk : Fintype.card K = 4) (ht : ∀ e, tag (R e) = tag e) (hp : ∀ e, p (R e) - p e = s e.1)
    (hopt : ∀ i, a i ≠ b i ↔ (marks tag s i).card = 3)
    (hr : ByCircuit R tag) (hl : Linked tag s)
    (hn : ∀ i, (marks tag s i).Nonempty)
    (hd : ∀ c : I → K, (∀ i, c i = a i ∨ c i = b i) →
      ∀ v, s v = 0 → Label tag p c (v, false) ≠ Label tag p c (v, true))
    (o : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c o (l i) o) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        objective c (graphPoint 4 (edge R)) := by
  obtain ⟨c, hc, hm⟩ := marked_choice ht hp hopt
  have he : ∀ f h, Fits R tag p c f h → ∀ u v, f u = f v ∧ h u = h v :=
    fun f h hf => hf.constants ht hp hr (fun _ h => hl.labels fun i _ => h i) hn
      (hd c hc) (hl.labels (hm f h hf))
  obtain ⟨q, hq, hx, hy⟩ := colors_of_steps hk (label_step ht hp c) he
  apply hq.pencil.independent.tours hq.connected _ (Binary.triple_flow hx hy) o
  intro g
  simp only [edge, sum_add_distrib]
  rw [Equiv.sum_comp R (fun e => g e.1), CharTwo.add_self_eq_zero]

#print axioms marked_tours

end RailBridge.Chords
