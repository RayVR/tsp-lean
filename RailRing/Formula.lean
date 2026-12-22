import RailRing.Packing

/-!
# The exact fraction of single laps

Count the weight on transitions that differ from a two-lap pattern.
The maximum mass of single laps is the minimum of these counts and the total slot weight.
This formula holds for real and integer flows, with no increase in the denominator.
-/

namespace RailRing
open Finset
noncomputable section

variable {n : ℕ} [NeZero n] {A : AddSubgroup ℝ} {p : Weights n}
  {w : Flow n} {f : Word n} {m : ℝ}

def misses (w : Flow n) (f : Word n) : ℝ :=
  ∑ i, ∑ a, w i a (!step f i a)

theorem lap_misses (u f : Word n) : misses (lap u) f =
    ∑ i, if u (i+1) = !step f i (u i) then (1:ℝ) else 0 := by
  simp [misses, lap, ite_and, ← ite_sum_zero]

theorem misses_load (p : Weights n) (f : Word n) :
    misses (load p) f = ∑ u, p u * misses (lap u) f := by
  unfold misses load
  simp_rw [sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Word n)))]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Word n)))]
  simp only [← mul_sum]

theorem Packing.misses_le (hp : Packing A w p) (hf : Twisted f) :
    (∑ u, p u) ≤ misses w f := by
  refine le_trans (b := misses (load p) f) ?_
    (sum_le_sum fun i _ => sum_le_sum fun a _ => sub_nonneg.mp (hp.available i a _))
  rw [misses_load]
  refine sum_le_sum fun u _ => le_mul_of_one_le_right (hp.nonneg u) ?_
  rw [lap_misses]
  obtain ⟨i,hi⟩ := hf.miss u
  exact le_trans (by simp [hi])
    (single_le_sum (f := fun j => if u (j+1) = !step f j (u j) then (1:ℝ) else 0)
      (fun j _ => by dsimp only; split <;> norm_num) (mem_univ i))

/-- A packing with a positive residual supplies a pattern that attains the dual bound. -/
theorem Maximum.remainder (hp : Maximum A w p)
    (hw : Balanced w m) (hg : ∀ i a b, w i a b ∈ A)
    (h : (∑ v, p v) < m) :
    ∃ f, Twisted f ∧ misses w f = ∑ v, p v ∧
      (m - ∑ v, p v) / 2 ∈ A ∧
      ∀ i a b, rest w p i a b = ((m - ∑ v, p v) / 2) * pair f i a b := by
  obtain ⟨f,hf,h0⟩ := (hp.closed hg).matchings (hp.balanced hw) (sub_pos.mpr h)
  have he := hf.on_arc (hp.balanced hw) h0
  refine ⟨f,hf,?_,?_,?_⟩
  · have hmid : misses w f = misses (load p) f := by
      exact sum_congr rfl fun i _ =>
        sum_congr rfl fun a _ => sub_eq_zero.mp (h0 i a)
    rw [hmid, misses_load]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : 0 < p u
    · obtain ⟨i,hi,honly⟩ := hp.unique_miss hw hg h hf h0 u hu
      rw [lap_misses, sum_eq_single_of_mem i (mem_univ _)]
      · simp [hi]
      · intro j _ hj
        exact if_neg fun h' => hj (honly j h')
    · rw [le_antisymm (not_lt.mp hu) (hp.nonneg u), zero_mul]
  · rw [← he 0 false]
    exact hp.rest_mem hg _ _ _
  · intro i a b
    unfold pair
    split
    next h => rw [← h, he, mul_one]
    next h => rw [Bool.eq_not_of_ne (Ne.symm h), h0, mul_zero]

/-- The same minimum computes the maximum in each coefficient group. -/
theorem Maximum.formula (hp : Maximum A w p) (hw : Balanced w m)
    (hg : ∀ i a b, w i a b ∈ A) :
    IsLeast (insert m (misses w '' {f | Twisted f})) (∑ u, p u) := by
  refine ⟨?_, ?_⟩
  · rcases (hp.mass_le hw).eq_or_lt with he | hlt
    · exact Set.mem_insert_iff.mpr (Or.inl he)
    obtain ⟨f,hf,hc,-⟩ := hp.remainder hw hg hlt
    exact Set.mem_insert_of_mem _ ⟨f,hf,hc⟩
  · rintro _ (rfl|⟨f,hf,rfl⟩)
    · exact hp.mass_le hw
    exact hp.misses_le hf

theorem full_iff (hw : Balanced w m) (hA : IsClosed (A : Set ℝ))
    (hg : ∀ i a b, w i a b ∈ A) :
    (∃ p : Weights n, (∀ u, 0 ≤ p u) ∧ (∀ u, p u ∈ A) ∧
      (∑ u, p u) = m ∧ load p = w) ↔ ∀ f, Twisted f → m ≤ misses w f := by
  constructor
  · rintro ⟨p,hp,ha,hm,he⟩ f hf
    have h : Packing A w p := ⟨hp, ha, by simp [rest, he]⟩
    exact hm ▸ h.misses_le hf
  · intro h
    obtain ⟨p,hp⟩ := maximum_exists hw hA
    have he : (∑ u, p u) = m := by
      rcases (hp.mass_le hw).eq_or_lt with he|hlt
      · exact he
      obtain ⟨f,hf,hc,-⟩ := hp.remainder hw hg hlt
      exact (not_le.mpr hlt (hc ▸ h f hf)).elim
    refine ⟨p,hp.nonneg,hp.coeff,he,?_⟩
    funext i a b
    symm
    apply sub_eq_zero.mp
    refine le_antisymm ?_ (hp.available i a b)
    calc
      rest w p i a b ≤ ∑ s, ∑ t, rest w p i s t :=
        (single_le_sum (f := rest w p i a) (fun t _ => hp.available i a t)
          (mem_univ b)).trans (single_le_sum (f := fun s => ∑ t, rest w p i s t)
          (fun s _ => sum_nonneg fun t _ => hp.available i s t) (mem_univ a))
      _ = 0 := by rw [(hp.balanced hw).slot, he, sub_self]

theorem real_maximum (hw : Balanced w m) :
    ∃ p : Weights n, Packing ⊤ w p ∧
      IsLeast (insert m (misses w '' {f | Twisted f})) (∑ u, p u) := by
  obtain ⟨p,hp⟩ := maximum_exists (A := ⊤) hw isClosed_univ
  exact ⟨p,hp.toPacking,hp.formula hw fun _ _ _ => AddSubgroup.mem_top _⟩

theorem integer_maximum (hw : Balanced w m) (hg : ∀ i a b, ∃ z : ℤ, (z:ℝ) = w i a b) :
    ∃ p : Weights n, Packing (Int.castAddHom ℝ).range w p ∧
      IsLeast (insert m (misses w '' {f | Twisted f})) (∑ u, p u) := by
  obtain ⟨p,hp⟩ := maximum_exists (A := (Int.castAddHom ℝ).range) hw
    Int.isClosedEmbedding_coe_real.isClosed_range
  exact ⟨p,hp.toPacking,hp.formula hw hg⟩

/-- Each integral table that has a complete real packing has an integral packing.
The output gives a natural multiplicity for each lap. -/
theorem integral_laps (hw : Balanced w m) (hg : ∀ i a b, ∃ z : ℤ, (z:ℝ) = w i a b)
    (hp : ∀ u, 0 ≤ p u) (hm : (∑ u, p u) = m) (he : load p = w) :
    ∃ k : Word n → ℕ, (∑ u, (k u : ℝ)) = m ∧ load (fun u => k u) = w := by
  have h := (full_iff (A := ⊤) hw isClosed_univ
    (fun _ _ _ => AddSubgroup.mem_top _)).mp ⟨p,hp,fun _ => AddSubgroup.mem_top _,hm,he⟩
  obtain ⟨q,hq,hz,ht,hu⟩ :=
    (full_iff (A := (Int.castAddHom ℝ).range) hw
      Int.isClosedEmbedding_coe_real.isClosed_range hg).mpr h
  have hn (u : Word n) : ∃ z : ℕ, (z:ℝ) = q u := by
    obtain ⟨z,hz'⟩ := hz u
    change (z:ℝ) = q u at hz'
    have h0 : 0 ≤ (z:ℝ) := hz'.symm ▸ hq u
    have hpos : 0 ≤ z := by exact_mod_cast h0
    refine ⟨z.toNat, ?_⟩
    rw [← hz', ← Int.cast_natCast, Int.toNat_of_nonneg hpos]
  choose k hk using hn
  exact ⟨k, by simpa only [hk] using ht, by rw [show (fun u => (k u:ℝ)) = q from funext hk, hu]⟩

#print axioms Maximum.formula
#print axioms full_iff
#print axioms real_maximum
#print axioms integer_maximum
#print axioms integral_laps

end
end RailRing
