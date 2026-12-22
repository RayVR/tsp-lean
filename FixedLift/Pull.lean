import RelabelPoint
import FourFeasible
import FixedLift.Contract

/-!
# Copies of a city at a fixed denominator

Divide the incident units into two equal groups. Join the two copies by a unit edge.
No cut that separates the copies can cost less than two.
-/

open scoped BigOperators
namespace FractionalCuts
open Finset CutObjectives PairMeanCost

noncomputable section

private theorem exists_bounded_sum {A : Type} [DecidableEq A]
    (s : Finset A) (m : A → ℕ) {k : ℕ} (hk : k ≤ ∑ a ∈ s, m a) :
    ∃ p : A → ℕ, (∀ a, p a ≤ m a) ∧ ∑ a ∈ s, p a = k := by
  induction s using Finset.induction_on generalizing k with
  | empty => exact ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, by simp at hk; simp [hk]⟩
  | @insert a s ha ih =>
    rw [sum_insert ha] at hk
    obtain ⟨p,hp,he⟩ := ih (k := k - m a) (by omega)
    refine ⟨fun i ↦ if i = a then min k (m a) else p i, ?_, ?_⟩
    · intro i
      by_cases h : i = a <;> simp [h,hp]
    · rw [sum_insert ha]
      have hs : ∑ i ∈ s, (if i = a then min k (m a) else p i) = k - m a := by
        refine (sum_congr rfl fun i hi ↦ if_neg ?_).trans he
        exact ne_of_mem_of_not_mem hi ha
      rw [hs, if_pos rfl]
      omega

/-- The cut test needs only the shores disjoint from the two ends of a unit edge. -/
private theorem cuts_away {W : Type} [Fintype W] [DecidableEq W]
    {z : W → W → ℝ} (hs : ∀ a b, z a b = z b a) (hn : ∀ a b, 0 ≤ z a b)
    (hd : ∀ a, degree z a = 2) {u v : W} (huv : z u v = 1)
    (h : ∀ S : Finset W, S.Nonempty → u ∉ S → v ∉ S → 2 ≤ cutWeight z S)
    (S : Finset W) (hS : S.Nonempty) (hp : S ≠ univ) : 2 ≤ cutWeight z S := by
  have avoid (A : Finset W) (ha : A.Nonempty) (hu : u ∉ A) : 2 ≤ cutWeight z A := by
    by_cases hv : v ∈ A
    · by_cases he : ((Aᶜ ∪ {v} : Finset W)ᶜ).Nonempty
      · have h₁ := h _ he (by simp [hu]) (by simp)
        rw [cutWeight_compl hs] at h₁
        have hdisj : Disjoint Aᶜ ({v} : Finset W) := by simp [hv]
        have hs' := TightChain.cutWeight_union_of_disjoint hs hdisj
        rw [cutWeight_compl hs A] at hs'
        have hm := TightChain.crossWeight_mono hn (singleton_subset_iff.mpr (mem_compl.mpr hu))
          (Subset.refl ({v} : Finset W))
        have h₂ : 1 ≤ crossWeight z Aᶜ {v} := by
          simpa only [crossWeight, sum_singleton, huv] using hm
        have h₃ : cutWeight z {v} = 2 := hd v
        linarith
      · have hAv : A = {v} := by
          refine Subset.antisymm ?_ (singleton_subset_iff.mpr hv)
          intro i hi
          by_contra hne
          exact he ⟨i,by simp [hi, show i ≠ v by simpa using hne]⟩
        rw [hAv]
        exact (hd v).ge
    · exact h A ha hu hv
  by_cases hu : u ∈ S
  · rw [← cutWeight_compl hs]
    exact avoid Sᶜ (nonempty_iff_ne_empty.mpr (mt (compl_eq_empty_iff S).mp hp)) (by simp [hu])
  · exact avoid S hS hu

private def splitTable {V : Type} [Fintype V] [DecidableEq V]
    (x : V → V → ℝ) (r : V) (p : {a : V // a ≠ r} → ℝ) :
    ({a : V // a ≠ r} ⊕ Bool) → ({a : V // a ≠ r} ⊕ Bool) → ℝ
  | .inl a, .inl b => x a b
  | .inl a, .inr false => p a
  | .inr false, .inl a => p a
  | .inl a, .inr true => x a r - p a
  | .inr true, .inl a => x a r - p a
  | .inr a, .inr b => if a = b then 0 else 1

private def splitProjection {V : Type} (r : V) :
    ({a : V // a ≠ r} ⊕ Bool) → V
  | .inl a => a
  | .inr _ => r

private theorem splitTable_objective {V : Type} [Fintype V] [DecidableEq V]
    (x c : V → V → ℝ) (r : V) (p : {a : V // a ≠ r} → ℝ)
    (hxsymm : ∀ a b, x a b = x b a) (hc0 : ∀ a, c a a = 0) :
    objective (fun a b ↦ c (splitProjection r a) (splitProjection r b))
        (splitTable x r p) = objective c x := by
  classical
  unfold objective
  congr 1
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_bool, splitProjection, splitTable, hc0, zero_mul, add_zero]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun a ↦ ∑ b, c a b * x a b) r]
  simp_rw [Fintype.sum_eq_add_sum_subtype_ne (fun b ↦ c _ b * x _ b) r]
  simp only [hc0, zero_mul, zero_add]
  have hr (a : {a : V // a ≠ r}) : x r a = x a r := hxsymm r a
  simp_rw [hr]
  ring_nf
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

private theorem splitTable_feasible {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (r : V)
    (p : {a : V // a ≠ r} → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hpx : ∀ a, p a ≤ x a r)
    (hp1 : ∑ a, p a = 1) : SubtourFeasible (splitTable x r p) := by
  classical
  let z := splitTable x r p
  have sum_ne (f : V → ℝ) :
      ∑ a : {a : V // a ≠ r}, f a = ∑ a ∈ univ.erase r, f a := by
    exact (Finset.sum_subtype (p := fun a : V ↦ a ≠ r) (univ.erase r)
      (fun a ↦ by simp) f).symm
  have hxsum : ∑ a : {a : V // a ≠ r}, x a r = 2 := by
    rw [sum_ne (fun a ↦ x a r)]
    have hrow := hx.row_sum r
    rw [← add_sum_erase univ (x r) (mem_univ r), hx.diag_zero, zero_add] at hrow
    rw [← hrow]
    exact sum_congr rfl fun a ha ↦ hx.symm a r
  have hzsymm (u v : {a : V // a ≠ r} ⊕ Bool) : z u v = z v u := by
    rcases u with a | a <;> rcases v with b | b
    · exact hx.symm a b
    · cases b <;> rfl
    · cases a <;> rfl
    · simp [z, splitTable, eq_comm]
  have hzdiag (u : {a : V // a ≠ r} ⊕ Bool) : z u u = 0 := by
    rcases u with a | a
    · exact hx.diag_zero a
    · simp [z, splitTable]
  have hznn (u v : {a : V // a ≠ r} ⊕ Bool) : 0 ≤ z u v := by
    rcases u with a | a <;> rcases v with b | b
    · exact hx.nonneg a b
    · cases b
      · exact hp0 a
      · exact sub_nonneg.mpr (hpx a)
    · cases a
      · exact hp0 b
      · exact sub_nonneg.mpr (hpx b)
    · simp only [z, splitTable]
      split <;> norm_num
  have hzrow (u : {a : V // a ≠ r} ⊕ Bool) : ∑ v, z u v = 2 := by
    rcases u with a | a
    · rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [z, splitTable]
      have hrow := hx.row_sum a
      rw [← add_sum_erase univ (x a) (mem_univ r)] at hrow
      rw [sum_ne (fun b ↦ x a b)]
      linarith
    · rw [Fintype.sum_sum_type, Fintype.sum_bool]
      cases a
      · simp only [z, splitTable, ↓reduceIte, Bool.false_eq_true, zero_add]
        rw [hp1]
        norm_num
      · simp only [z, splitTable, Bool.true_eq_false, ↓reduceIte, add_zero]
        rw [sum_sub_distrib, hxsum, hp1]
        norm_num
  have hdeg := TightChain.degree_eq_two_of_row_sum hzdiag hzrow
  refine ⟨hzsymm, hzdiag, hznn, hdeg, cuts_away hzsymm hznn hdeg
    (u := .inr false) (v := .inr true) (by simp [z, splitTable]) ?_⟩
  intro S hSne hf ht
  let T : Finset V := S.image (splitProjection r)
  have hr : r ∉ T := by
    intro h
    obtain ⟨u,hu,he⟩ := mem_image.mp h
    rcases u with a|a
    · exact a.property he
    · cases a <;> contradiction
  have hmem (i : {a : V // a ≠ r} ⊕ Bool) : splitProjection r i ∈ T ↔ i ∈ S := by
    refine ⟨?_,fun h ↦ mem_image_of_mem _ h⟩
    intro hi
    obtain ⟨u,hu,he⟩ := mem_image.mp hi
    rcases u with a|a
    · rcases i with b|b
      · rwa [← (Subtype.ext he : a = b)]
      · exact (a.property he).elim
    · cases a <;> contradiction
  have hd : delta S = fun i j ↦ delta T (splitProjection r i) (splitProjection r j) := by
    funext i j
    simp [delta, hmem]
  rw [← objective_delta hzsymm, hd, splitTable_objective x _ r p hx.symm (by simp [delta]),
    objective_delta hx.symm]
  exact hx.subtour T (hSne.image _) (fun h ↦ hr (h.symm ▸ mem_univ r))

private theorem split_fixed_denominator {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (r : V) {d : ℕ} (hd : 0 < d)
    (hint : NatScaled d x) :
    ∃ z : ({a : V // a ≠ r} ⊕ Bool) → ({a : V // a ≠ r} ⊕ Bool) → ℝ,
      SubtourFeasible z ∧
      NatScaled d z ∧
      ∀ c : V → V → ℝ, (∀ a, c a a = 0) →
        objective (fun a b ↦ c (splitProjection r a) (splitProjection r b)) z = objective c x := by
  classical
  have harm (a : {a : V // a ≠ r}) : ∃ n : ℕ, (d : ℝ) * x a r = n :=
    hint a r
  choose m hm using harm
  have hmsum : ∑ a, m a = 2 * d := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum, Nat.cast_mul]
    simp_rw [← hm]
    rw [← Finset.mul_sum, show ∑ a : {a : V // a ≠ r}, x a r = 2 by
      have hrow := hx.row_sum r
      rw [← add_sum_erase univ (x r) (mem_univ r), hx.diag_zero, zero_add] at hrow
      rw [← hrow]
      rw [Finset.sum_subtype (p := fun a : V ↦ a ≠ r) (univ.erase r) (by simp)]
      exact sum_congr rfl fun a ha ↦ hx.symm a r]
    ring
  have hdle : d ≤ ∑ a ∈ (univ : Finset {a : V // a ≠ r}), m a := by
    rw [hmsum]
    omega
  obtain ⟨q, hqm, hqsum⟩ := exists_bounded_sum
    (univ : Finset {a : V // a ≠ r}) m hdle
  let p : {a : V // a ≠ r} → ℝ := fun a ↦ q a / d
  have hp0 (a) : 0 ≤ p a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpx (a) : p a ≤ x a r := by
    apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
    rw [mul_comm, show (d : ℝ) * x a r = m a from hm a]
    exact_mod_cast hqm a
  have hp1 : ∑ a, p a = 1 := by
    dsimp [p]
    rw [← Finset.sum_div, show ∑ a, (q a : ℝ) = d by exact_mod_cast hqsum]
    exact div_self (by exact_mod_cast hd.ne')
  let z := splitTable x r p
  have hs : SubtourFeasible z := splitTable_feasible hx r p hp0 hpx hp1
  refine ⟨z, hs, natScaled_of_int hs.nonneg ?_, ?_⟩
  · intro a b
    rcases a with a | a <;> rcases b with b | b
    · obtain ⟨n, hn⟩ := hint a b
      exact ⟨n, by simpa [z, splitTable] using hn⟩
    · cases b
      · refine ⟨q a, ?_⟩
        simp [z, splitTable, p]
        field_simp
      · obtain ⟨n, hn⟩ := hint a r
        refine ⟨n - q a, ?_⟩
        simp only [z, splitTable]
        rw [mul_sub, hn]
        simp [p]
        field_simp
    · cases a
      · refine ⟨q b, ?_⟩
        simp [z, splitTable, p]
        field_simp
      · obtain ⟨n, hn⟩ := hint b r
        refine ⟨n - q b, ?_⟩
        simp only [z, splitTable]
        rw [mul_sub, hn]
        simp [p]
        field_simp
    · by_cases hab : a = b
      · refine ⟨0, ?_⟩
        simp [z, splitTable, hab]
      · refine ⟨d, ?_⟩
        simp [z, splitTable, hab]
  · intro c hc
    exact splitTable_objective x c r p hx.symm hc

/-- A fixed-denominator subtour point lifts through each finite surjection. -/
theorem exists_fixed_denominator_pullback
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (hV : 3 ≤ Fintype.card V) (pi : W → V) (hpi : Function.Surjective pi)
    {x : V → V → ℝ} (hx : SubtourFeasible x) {d : ℕ} (hd : 0 < d)
    (hint : NatScaled d x) :
    ∃ z : W → W → ℝ, SubtourFeasible z ∧
      NatScaled d z ∧
      ∀ c : V → V → ℝ, (∀ a, c a a = 0) →
        objective (fun a b ↦ c (pi a) (pi b)) z = objective c x := by
  classical
  generalize hn : Fintype.card W = n
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases hpinj : Function.Injective pi
    · let e : W ≃ V := Equiv.ofBijective pi ⟨hpinj, hpi⟩
      let z : W → W → ℝ := fun a b ↦ x (e a) (e b)
      refine ⟨z, HalfCuts.subtourFeasible_relabel e hx, ?_, ?_⟩
      · intro a b
        simpa [z, e] using hint (e a) (e b)
      · intro c hc
        simpa [z, e] using HalfCuts.objective_relabel e c x
    · rw [Function.Injective] at hpinj
      push_neg at hpinj
      obtain ⟨w0, w1, hp, hw01⟩ := hpinj
      have hw10 : w1 ≠ w0 := Ne.symm hw01
      let W' := {w : W // w ≠ w0}
      let pi' : W' → V := fun w ↦ pi w
      have hpi' : Function.Surjective pi' := by
        intro v
        obtain ⟨w, rfl⟩ := hpi v
        by_cases hw : w = w0
        · subst w
          exact ⟨⟨w1, hw10⟩, hp.symm⟩
        · exact ⟨⟨w, hw⟩, rfl⟩
      have hlt : Fintype.card W' < n := by
        rw [← hn]
        have hVpos : 0 < Fintype.card V := by omega
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp hVpos
        obtain ⟨w, _⟩ := hpi v
        have hWpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
        simp [W', hWpos]
      obtain ⟨z', hz', hz'int, hz'obj⟩ := ih (Fintype.card W') hlt pi' hpi' rfl
      let r' : W' := ⟨w1, hw10⟩
      obtain ⟨zD, hzD, hzDint, hzDobj⟩ := split_fixed_denominator hz' r' hd hz'int
      let f : ({a : W' // a ≠ r'} ⊕ Bool) → W
        | .inl a => a.1.1
        | .inr false => w1
        | .inr true => w0
      have hfinj : Function.Injective f := by
        intro a b hab
        rcases a with a | a <;> rcases b with b | b
        · exact congrArg Sum.inl (Subtype.ext (Subtype.ext hab))
        · cases b
          · exfalso
            exact a.property (Subtype.ext hab)
          · exfalso
            exact a.1.property hab
        · cases a
          · exfalso
            exact b.property (Subtype.ext hab.symm)
          · exfalso
            exact b.1.property hab.symm
        · cases a <;> cases b
          · rfl
          · contradiction
          · contradiction
          · rfl
      have hfsurj : Function.Surjective f := by
        intro w
        by_cases hw0 : w = w0
        · exact ⟨Sum.inr true, hw0.symm⟩
        by_cases hw1 : w = w1
        · exact ⟨Sum.inr false, hw1.symm⟩
        · refine ⟨Sum.inl ⟨⟨w, hw0⟩, ?_⟩, rfl⟩
          intro he
          exact hw1 (congrArg Subtype.val he)
      let e : ({a : W' // a ≠ r'} ⊕ Bool) ≃ W := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
      have hproj (a) : pi (e a) = pi' (splitProjection r' a) := by
        change pi (f a) = pi' (splitProjection r' a)
        rcases a with a | a
        · rfl
        · cases a
          · rfl
          · exact hp
      have hproj' (w : W) : pi w = pi' (splitProjection r' (e.symm w)) := by
        rw [← hproj (e.symm w), e.apply_symm_apply]
      let z : W → W → ℝ := fun a b ↦ zD (e.symm a) (e.symm b)
      refine ⟨z, HalfCuts.subtourFeasible_relabel e.symm hzD, ?_, ?_⟩
      · intro a b
        simpa [z] using hzDint (e.symm a) (e.symm b)
      · intro c hc
        have hD := hzDobj (fun a b ↦ c (pi' a) (pi' b)) (fun a ↦ hc (pi' a))
        have hbase := hz'obj c hc
        have hrel := HalfCuts.objective_relabel e.symm
          (fun a b ↦ c (pi' (splitProjection r' a)) (pi' (splitProjection r' b))) zD
        rw [hD, hbase] at hrel
        simpa only [z, hproj'] using hrel
end
end FractionalCuts

#print axioms FractionalCuts.exists_fixed_denominator_pullback
