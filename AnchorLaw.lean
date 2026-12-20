import AnchorClasses
import DefectPrice

/-!
# Limit on missing classes

Remove a fixed set of labels from the image of `h`.
For each other missing label, `Function.invFun h` gives a vertex in `M i`.
Add the vertex limit for these labels to get the limit on the sum.
-/

namespace RailBridge
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

variable [Nonempty V] {I : Type} [Fintype I]

/-- Remove a fixed number of labels before the count. -/
theorem missing_mean (h : V → V) (M : I → Finset V) (p : I → ℝ) (d : ℕ) (δ : ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hm : ∀ v, (∑ i, p i * (if v ∈ M i then (1:ℝ) else 0)) ≤ δ) :
    (∑ i, p i * (((((univ.image h) \ ((univ \ M i).image h)).card - d : ℕ) : ℝ))) ≤
      (((univ.image h).card - d : ℕ) : ℝ) * δ := by
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (min_le_right d (univ.image h).card)
  let L := univ.image h \ B
  have hL : L.card = (univ.image h).card - d := by
    have hb' : L.card + B.card = (univ.image h).card := card_sdiff_add_card_eq_card hB
    omega
  have hrep (i : I) :
      (((((univ.image h) \ ((univ \ M i).image h)).card - d : ℕ) : ℝ)) ≤
        ∑ c ∈ L, if Function.invFun h c ∈ M i then (1:ℝ) else 0 := by
    rw [sum_boole]
    apply Nat.cast_le.mpr
    refine le_trans (Nat.sub_le_sub_left (hb.le.trans (min_le_left d _)) _)
      (le_trans (le_card_sdiff B _) (card_le_card ?_))
    intro c hc
    obtain ⟨hcS, hcne⟩ := mem_sdiff.mp hc
    obtain ⟨hcim, hcnot⟩ := mem_sdiff.mp hcS
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hcim, hcne⟩, ?_⟩
    obtain ⟨u, _, hu⟩ := mem_image.mp hcim
    have hinv : h (Function.invFun h c) = c := Function.invFun_eq ⟨u, hu⟩
    change Function.invFun h c ∈ M i
    apply Classical.byContradiction
    intro hnm
    exact hcnot (mem_image.mpr ⟨Function.invFun h c, mem_sdiff.mpr ⟨mem_univ _, hnm⟩, hinv⟩)
  calc
    (∑ i, p i * (((((univ.image h) \ ((univ \ M i).image h)).card - d : ℕ) : ℝ)))
      ≤ ∑ i, p i * (∑ c ∈ L, if Function.invFun h c ∈ M i then (1 : ℝ) else 0) :=
        sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hrep i) (hp i)
    _ = ∑ i, ∑ c ∈ L, p i * (if Function.invFun h c ∈ M i then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]
    _ = ∑ c ∈ L, ∑ i, p i * (if Function.invFun h c ∈ M i then (1 : ℝ) else 0) :=
        sum_comm
    _ ≤ ∑ _c ∈ L, δ :=
        sum_le_sum fun c _ => hm (Function.invFun h c)
    _ = (((univ.image h).card - d : ℕ) : ℝ) * δ := by
        rw [sum_const, nsmul_eq_mul, hL]

#print axioms missing_mean

end RailBridge

/-!
# The mean residual rank with missing classes

A class of the partition can contain only vertices in `M`.
Use one choice to connect each such class to a vertex in the complement of `M`.
The other choices pay for a fraction of the cost that remains.
-/

namespace RailBridge
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable [Nonempty V]

/-- The correction is zero if the number of missing classes is at most six. -/
theorem anchor_residual (g : V → V × V) (M : Finset V) (X : Finset (V × V))
    (hsize : 2 ≤ (univ \ M).card)
    (hx : ∀ e ∈ X, e.1 ∉ M ∧ e.2 ∉ M)
    (hg : ∀ v ∈ M, (g v).1 ∉ M ∧ (g v).2 ∉ M)
    (hc : ∀ b : V → Bool, (∀ e ∈ X, b e.1 = b e.2) →
      (∃ v ∉ M, ∃ w ∉ M, b v ≠ b w) →
      4 ≤ (univ.filter fun e => b (g e).1 ≠ b (g e).2).card)
    (h : V → V) (f : Finset V → V → V)
    (hf : ∀ σ, ∀ e ∈ X, f σ e.1 = f σ e.2)
    (he : ∀ σ v, f σ v = f σ (if v ∈ σ then (g v).1 else (g v).2))
    (hh : ∀ σ v w, h v = h w → f σ v = f σ w) :
    (∑ σ, (((univ.image (f σ)).card - 1 : ℕ) : ℝ)) ≤
      2 ^ Fintype.card V * (fee id (fun _ => 1) (X ∪ univ.filter (fun e : V × V => h e.1 = h e.2)) / 4 +
        ((((univ.image h) \ ((univ \ M).image h)).card - 6 : ℕ) : ℝ) / 8) := by
  obtain ⟨D, hd, hD, hi⟩ := choose_missing h M
  rw [← hD, card_image_of_injOn hi, split_choices D]
  let Z := (X ∪ univ.filter (fun e : V × V => h e.1 = h e.2))
  let s := univ \ D
  have hs : 2 ≤ s.card := hsize.trans
    (card_le_card (sdiff_subset_sdiff (Subset.refl _) hd))
  have hn : D.card + s.card = Fintype.card V := by
    rw [Nat.add_comm, show s = univ \ D from rfl,
      card_sdiff_add_card_eq_card (subset_univ D), card_univ]
  rw [← hn, pow_add, mul_assoc]
  refine le_trans (sum_le_sum (g := fun _ => 2 ^ s.card *
      (fee id (fun _ => 1) Z / 4 + ((D.card - 6 : ℕ) : ℝ) / 8)) ?_) ?_
  · intro τ hτ
    let u (v : V) := if v ∈ τ then (g v).1 else (g v).2
    let Z' := Z ∪ (D.image fun v => (v,u v))
    have hu (v : V) (hv : v ∈ D) : u v ∉ M := by
      unfold u
      split
      · exact (hg _ (hd hv)).1
      · exact (hg _ (hd hv)).2
    have he1 : ∀ T ∈ s.powerset, ∀ e ∈ Z', f (τ ∪ T) e.1 = f (τ ∪ T) e.2 := by
      intro T hT e he'
      rcases mem_union.mp he' with heZ | hev
      · rcases mem_union.mp heZ with hX | hL
        · exact hf _ _ hX
        · exact hh _ _ _ (mem_filter.mp hL).2
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hev
        have hnT : v ∉ T := fun h => (mem_sdiff.mp (mem_powerset.mp hT h)).2 hv
        simpa only [mem_union, hnT, or_false, u] using he (τ ∪ T) v
    have he2 : ∀ T ∈ s.powerset, ∀ v ∈ s, f (τ ∪ T) v =
        f (τ ∪ T) (if v ∈ T then (g v).1 else (g v).2) := by
      intro T _ v hv
      have hnτ : v ∉ τ := fun h => (mem_sdiff.mp hv).2 (mem_powerset.mp hτ h)
      simpa only [mem_union, hnτ, false_or] using he (τ ∪ T) v
    have hdens := anchor_density g h M D u X hc hu (le_of_eq hD.symm)
    have hF : fee id (fun _ => 1) Z' ≤ fee id (fun _ => 1) Z - D.card :=
      anchor_fee h M D u X hx hu (le_of_eq hD) hi
    refine le_trans (anchor_rank g id s Z' 2 (((D.card - 2 : ℕ) : ℝ) / 2)
      hs hdens (fun T => f (τ ∪ T)) he1 he2) ?_
    have hr : (3 : ℝ) * ((D.card - 2 : ℕ) : ℝ) ≤ 2 * D.card + ((D.card - 6 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 * (D.card - 2) ≤ 2 * D.card + (D.card - 6) by omega)
    have ht : (2:ℝ) ^ s.card = 2 ^ (s.card - 2) * 4 := by
      nth_rw 1 [← Nat.sub_add_cancel hs]
      rw [pow_add]
      norm_num
    rw [ht]
    have hpos : (0:ℝ) ≤ 2 ^ (s.card - 2) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hF hpos, mul_le_mul_of_nonneg_left hr hpos]
  · simp only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, le_refl, Z]

#print axioms anchor_residual

end RailBridge

/-!
# A mean rank bound for random sets of free edges

The initial law limits the mean rank. Independent endpoint choices decrease its contribution by a factor of four.
The second term depends on the frequency of vertices in `M`.
-/

namespace RailBridge
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable [Nonempty V] {I : Type} [Fintype I]

/-- The second term is zero for partitions with at most six classes. -/
theorem RankBound.endpoints {X : I → Finset (V × V)} {p : I → ℝ} {t : ℝ}
    (hr : RankBound id X p t) (hp : ∀ i, 0 ≤ p i)
    (g : I → V → V × V) (M : I → Finset V) (δ : ℝ)
    (hm : ∀ v, (∑ i, p i * (if v ∈ M i then (1:ℝ) else 0)) ≤ δ)
    (hs : ∀ i, 2 ≤ (univ \ M i).card)
    (hx : ∀ i, ∀ e ∈ X i, e.1 ∉ M i ∧ e.2 ∉ M i)
    (hg : ∀ i, ∀ v ∈ M i, (g i v).1 ∉ M i ∧ (g i v).2 ∉ M i)
    (hc : ∀ i, ∀ b : V → Bool, (∀ e ∈ X i, b e.1 = b e.2) →
      (∃ v ∉ M i, ∃ w ∉ M i, b v ≠ b w) →
      4 ≤ (univ.filter fun e => b (g i e).1 ≠ b (g i e).2).card)
    (h : V → V) (f : I → Finset V → V → V)
    (hf : ∀ i σ, ∀ e ∈ X i, f i σ e.1 = f i σ e.2)
    (he : ∀ i σ v, f i σ v = f i σ (if v ∈ σ then (g i v).1 else (g i v).2))
    (hh : ∀ i σ v w, h v = h w → f i σ v = f i σ w) :
    (∑ i, ∑ σ, p i / 2 ^ Fintype.card V * (((univ.image (f i σ)).card - 1 : ℕ) : ℝ)) ≤
      (((univ.image h).card - 1 : ℕ) : ℝ) * t / 4 +
        (((univ.image h).card - 6 : ℕ) : ℝ) * δ / 8 := by
  have hpr := (rank_iff_defect hp).mp hr h
  have hmiss := missing_mean h M p 6 δ hp hm
  let K (i : I) : ℝ := ((((univ.image h) \ ((univ \ M i).image h)).card - 6 : ℕ) : ℝ)
  refine le_trans (sum_le_sum (g := fun i => p i * defect id (X i) h / 4 + p i * K i / 8)
    (fun i _ => ?_)) ?_
  · have hsub := anchor_residual (g i) (M i) (X i) (hs i) (hx i) (hg i) (hc i)
      h (f i) (hf i) (he i) (hh i)
    rw [← mul_sum]
    have hn : (0:ℝ) < 2 ^ Fintype.card V := by positivity
    refine (mul_le_mul_of_nonneg_left hsub (div_nonneg (hp i) hn.le)).trans_eq ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hn.ne']
    simp only [K, defect, image_id]
    ring
  · rw [sum_add_distrib, ← sum_div, ← sum_div]
    exact add_le_add (div_le_div_of_nonneg_right hpr (by norm_num))
      (div_le_div_of_nonneg_right hmiss (by norm_num))

#print axioms RankBound.endpoints

end RailBridge
