import RemovableCycles.LiftWeights

/-!
# Mix the admissible splits

Price the three possible partners of one edge. Use the cheapest admissible split.
Every more expensive partner gets at most one third. Every cheaper partner
must be blocked, so it gets at least one third.
-/

namespace RailBridge.RemovableCycles
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {v : V} {m : Finset E → ℝ} {A : Finset E} {e f : E}

variable {J : Type} [Fintype J] {z : J → ℝ} {M : J → Finset E → ℝ}

def mix (z : J → ℝ) (M : J → Finset E → ℝ) (A : Finset E) : ℝ :=
  ∑ j, z j * M j A

omit [DecidableEq V] in
theorem joint_mix (z : J → ℝ) (M : J → Finset E → ℝ) (e f : E) :
    joint (mix z M) e f = ∑ j, z j * joint (M j) e f := by
  simp only [joint,mix,ite_sum_zero,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]

theorem AwayLaw.mix (h : ∀ j, AwayLaw g v (M j)) (hz : ∀ j, 0 ≤ z j) (hs : ∑ j, z j = 1) :
    AwayLaw g v (mix z M) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact fun A => sum_nonneg fun j _ => mul_nonneg (hz j) ((h j).nonneg A)
  · intro A ha
    by_contra hn
    apply ha
    exact sum_eq_zero fun j _ => mul_eq_zero_of_right _ (by
      by_contra hm
      exact hn ((h j).support _ hm))
  · intro e
    rw [joint_mix]
    simp only [fun j => (h j).unit e,mul_one,hs]
  intro e f he hne
  rw [joint_mix]
  calc
    _ ≤ ∑ j, z j * (1/3) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((h j).outside _ _ he hne) (hz j)
    _ = 1/3 := by rw [← sum_mul,hs,one_mul]

omit [DecidableEq V] [Fintype E] in
private theorem balance (T : Finset E) (ht : T.card = 3) [Nonempty J] (d : J → ↥T)
    (L : J → ↥T → ℝ) (hn : ∀ j i, 0 ≤ L j i) (hs : ∀ j, ∑ i, L j i = 1)
    (hd : ∀ j, 2/3 ≤ L j (d j)) (hb : ∀ i, (∀ j, d j ≠ i) → ∀ j, 1/3 ≤ L j i) :
    ∃ z : J → ℝ, (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
      ∀ i, (∑ j, z j * L j i) ≤ 1/3 := by
  apply load_distribution (b := fun _ => 1/3) L
  intro w _
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun k => w (d k)) univ_nonempty
  refine ⟨j,?_⟩
  have hle (i : ↥T) : L j i * (w i - w (d j)) ≤ 1/3 * (w i - w (d j)) := by
    rcases lt_trichotomy (w i) (w (d j)) with h|h|h
    · have hu : ∀ k, d k ≠ i := by
        rintro k rfl
        exact (not_lt.mpr (hj k (mem_univ _))) h
      exact mul_le_mul_of_nonpos_right (hb i hu j) (sub_nonpos.mpr h.le)
    · rw [h,sub_self,mul_zero,mul_zero]
    have hi : i ≠ d j := fun hh => (ne_of_lt h) (congrArg w hh.symm)
    have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ {i,d j})
      (f := L j) (fun d _ _ => hn _ d)
    rw [sum_pair hi,hs] at h2
    exact mul_le_mul_of_nonneg_right (by linarith [hd j]) (sub_nonneg.mpr h.le)
  have hsum := sum_le_sum (s := univ) (fun i _ => hle i)
  have hconst : ∑ _i : ↥T, (1/3 : ℝ) = 1 := by
    rw [sum_const,card_univ,Fintype.card_coe,ht,nsmul_eq_mul]
    norm_num
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,hconst] at hsum
  exact (sub_le_sub_iff_right _).mp hsum

theorem balance_star (hg : Quartic g) (he : e ∈ star g v)
    (h : ∀ f ∈ (star g v).erase e, ¬ Blocked g v e f →
      ∃ m, AwayLaw g v m ∧ 2/3 ≤ joint m e f) :
    ∃ m, AwayLaw g v m ∧ ∀ f ∈ (star g v).erase e, joint m e f ≤ 1/3 := by
  classical
  let T := (star g v).erase e
  have ht : T.card = 3 := by rw [card_erase_of_mem he,hg.degree]
  let B := fun f : ↥T => Blocked g v e f.val
  let J := {f : ↥T // ¬ B f}
  haveI : Nonempty J := by
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < T.card by omega)
    by_cases hb : Blocked g v e x
    · exact ⟨⟨⟨y,hy⟩,fun h' => hne (Blocked.unique hg (mem_erase.mp hx).1.symm
        (mem_erase.mp hy).1.symm hb h')⟩⟩
    exact ⟨⟨⟨x,hx⟩,hb⟩⟩
  choose M hM hd using fun j : J => h j.val.val j.val.property j.property
  let L := fun j : J => fun i : ↥T => joint (M j) e i.val
  have hs (j) : ∑ i, L j i = 1 := by
    rw [show (∑ i, L j i) = ∑ f ∈ T, joint (M j) e f from sum_coe_sort T (joint (M j) e)]
    have hh := sum_erase_add _ (joint (M j) e) he
    rw [(hM j).star_sum hg he,(hM j).unit] at hh
    exact add_right_cancel (hh.trans (by norm_num : (2 : ℝ) = 1 + 1))
  have hb (i : ↥T) (hi : ∀ j : J, j.val ≠ i) (j : J) : 1/3 ≤ L j i := by
    have hbi : B i := Classical.byContradiction fun hn => hi ⟨i,hn⟩ rfl
    exact (hM j).blocked hbi (mem_erase.mp i.property).1.symm
  obtain ⟨z,hz,hz1,hl⟩ := balance T ht (fun j : J => j.val) L
    (fun j _ => joint_nonneg (hM j).toLaw _ _) hs hd hb
  refine ⟨_,AwayLaw.mix hM hz hz1,fun f hf => ?_⟩
  rw [joint_mix]
  exact hl ⟨f,hf⟩

end
end RailBridge.RemovableCycles
