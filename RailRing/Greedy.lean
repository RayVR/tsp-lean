import RailRing.Formula

/-!
# A sharp limit for repeated removal of single laps

A residual with no single lap certifies only a fraction 1/n of the maximum.
This fraction occurs at each odd size at least three, even with integral counts.
-/

namespace RailRing
open Finset
noncomputable section

variable {n : ℕ} [NeZero n] {w : Flow n} {m : ℝ} {p q : Weights n}
    {A B : AddSubgroup ℝ}

/-- The first residual has no single lap. Compare the size of this packing with all others. -/
theorem greedy_bound (hw : Balanced w m) (hp : Packing A w p) (hq : Packing B w q)
    (hc : Closed (rest w p)) : ∑ u, q u ≤ n * ∑ u, p u := by
  rcases (hp.mass_le hw).eq_or_lt with he|hl
  · refine (hq.mass_le hw).trans ?_
    rw [← he]
    exact le_mul_of_one_le_left (sum_nonneg fun u _ => hp.nonneg u)
      (by exact_mod_cast NeZero.one_le)
  obtain ⟨f,hf,h0⟩ := hc.matchings (hp.balanced hw) (sub_pos.mpr hl)
  have he : misses w f = misses (load p) f :=
    sum_congr rfl fun i _ => sum_congr rfl fun a _ => sub_eq_zero.mp (h0 i a)
  refine (hq.misses_le hf).trans ?_
  rw [he, misses_load, mul_comm, sum_mul]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hp.nonneg u)
  rw [lap_misses]
  refine le_trans (b := ∑ _ : Fin n, (1:ℝ)) ?_ (by simp)
  exact sum_le_sum fun _ _ => by split <;> norm_num

private theorem flip_twisted (ho : Odd n) : Twisted (fun _ : Fin n => true) := by
  intro u hu
  have he (i : Fin n) : (!(u i)) = u (i+1) := by
    simpa [step] using (pair_pos _ _ _ _).mp (hu i)
  let a (i : Fin n) := if u i then 1 else 0
  have hsum : ∑ i, a i + ∑ i, a i = n := by
    conv_lhs => rhs; rw [← Equiv.sum_comp (Equiv.addRight 1) a]
    rw [← sum_add_distrib]
    have h1 (i : Fin n) : a i + a (i+1) = 1 := by
      unfold a
      rw [← he]
      cases u i <;> simp
    simp [h1]
  obtain ⟨k,hk⟩ := ho
  omega

/-- Use one arc 00 and (n−1)/2 copies of 01 and 10 in each slot.
Removal of the all-zero lap leaves no lap. A different integer packing uses all n units. -/
theorem greedy_sharp (hn : 3 ≤ n) (ho : Odd n) :
    ∃ z : Flow n, Balanced z n ∧ (∀ i a b, ∃ k : ℕ, (k:ℝ) = z i a b) ∧
      (∀ i, z i false false = 1) ∧ Closed (z - lap (fun _ => false)) ∧
      (∃ k : Word n → ℕ, (∑ u, k u) = n ∧ load (fun u => k u) = z) := by
  obtain ⟨k,hk⟩ := ho
  have h2 : 1 ≤ k := by omega
  have h3 : 1 ≤ (k:ℝ) := by exact_mod_cast h2
  let u : Word n := fun _ => false
  let f : Word n := fun _ => true
  let z : Flow n := fun i a b => lap u i a b + k * pair f i a b
  have hv : Balanced z n := by
    refine ⟨fun i a b => add_nonneg ((lap_balanced u).nonneg i a b)
      (mul_nonneg (Nat.cast_nonneg k) ((pair_balanced f).nonneg i a b)),?_,?_⟩
    · intro i
      simp only [z,sum_add_distrib,← mul_sum,(lap_balanced u).slot,(pair_balanced f).slot]
      exact_mod_cast show 1 + k * 2 = n by omega
    · intro i a
      simp only [z,sum_add_distrib,← mul_sum,(lap_balanced u).state,(pair_balanced f).state]
  have hz (i : Fin n) (a b : Bool) : ∃ j : ℕ, (j:ℝ) = z i a b := by
    cases a <;> cases b <;> simp [z,lap,u,pair,f,step]
  refine ⟨z,hv,hz, by simp [z,lap,u,pair,f,step], ?_, ?_⟩
  · intro v h
    apply flip_twisted (n := n) ⟨k,hk⟩ v
    intro i
    have hx := h i
    simp only [z,u,Pi.sub_apply,add_sub_cancel_left] at hx
    exact pos_of_mul_pos_right hx (Nat.cast_nonneg k)
  have hmin (g : Word n) (_ : Twisted g) : (n:ℝ) ≤ misses z g := by
    rw [← show (∑ _ : Fin n, (1:ℝ)) = n by simp]
    apply sum_le_sum
    intro i _
    cases hg : g i <;> simp [Fintype.sum_bool, z, f, u, lap, pair, step, hg]
    linarith
  have hi (i : Fin n) (a b : Bool) : z i a b ∈ (Int.castAddHom ℝ).range := by
    obtain ⟨l,hl⟩ := hz i a b
    exact ⟨l,by simpa using hl⟩
  obtain ⟨p,hp,_,hs,he⟩ := (full_iff hv Int.isClosedEmbedding_coe_real.isClosed_range hi).mpr hmin
  obtain ⟨j,hj,hload⟩ := integral_laps hv hi hp hs he
  exact ⟨j, by exact_mod_cast hj, hload⟩

#print axioms greedy_bound
#print axioms greedy_sharp

end
end RailRing
