import ImprovementRank
import ThreeMarks

/-!
# The rank of the charged comparisons

At an optimum, retain the comparisons that already have the cheaper
value. Each other comparison can only improve. Thus the remaining
rank of the comparisons is at most the rank left after the repair.
-/

namespace RailBridge.Paired
open Finset Uniform Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E I J : Type} [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype E] [DecidableEq E] [Fintype I] [Fintype J]
    {g : E → V × V} {G : E → W × W} {r : Fin 4 → E} {s : Fin 4} {u : V}
    {P : Finset E} {w : E → ℝ} {c : (E → Bool) → ℝ} {ρ : ℝ}
    {q : I → ℝ} {x : I → E → Bool} {F : I → Finset E} {K : Submodule 𝔽 (E → 𝔽)}

omit [Fintype J] in
/-- Each independent change of a test that remains after the
restrictions must use a dimension of the remaining label space. -/
theorem BalancedTest.test_rank (h : BalancedTest g u r s w c ρ q x F)
    (hall : Connected G univ) (hg : ∀ U, Connected G U ↔ Away g u U)
    (hP : ∀ e, e ∈ P ↔ 0 < w e) {i : I} (hi : 0 < q i)
    (R : K →ₗ[𝔽] (J → 𝔽)) (S : Finset J)
    (hs : ∀ a : K, (∀ j ∈ S, R a j = 0) → R a ≠ 0 →
      let z e := x i e ^^ decide (a.val e = 1)
      Parity g z ∧ cutState (z ∘ r) = cutState (x i ∘ r) ∧ c z < c (x i)) :
    let L := (LinearMap.funLeft 𝔽 𝔽 (fun j : S => j.val)).comp R
    finrank 𝔽 (LinearMap.range R) + (∑ b, repairRank G (color (x i) b) P) ≤
      repairRank G ∅ P + finrank 𝔽 (LinearMap.range L) := by
  intro L
  obtain ⟨A,hA⟩ := (LinearMap.ker R).exists_isCompl
  let B := (LinearMap.ker L) ⊓ A
  have hz : (∑ e ∈ Pᶜ \ F i, w e) = 0 := by
    refine sum_eq_zero fun e he => le_antisymm ?_ (h.prices.1 e)
    exact not_lt.mp fun h' => mem_compl.mp (mem_sdiff.mp he).1 ((hP _).mpr h')
  have hh := (h.improvement_rank (K := B.map K.subtype) hall hg hi
    (Classical.arbitrary W) P Pᶜ (fun _ ha e he => ha e (mem_union_right _ he)) (by
      rintro _ ⟨a,ha,rfl⟩ hn
      have h₁ : ∀ j ∈ S, R a j = 0 :=
        fun j hj => congrFun (LinearMap.mem_ker.mp ha.1) ⟨j,hj⟩
      have h₂ : R a ≠ 0 := by
        intro h0
        have ha' : a ∈ (LinearMap.ker R) ⊓ A := ⟨LinearMap.mem_ker.mpr h0,ha.2⟩
        rw [hA.inf_eq_bot,Submodule.mem_bot] at ha'
        exact hn (by rw [ha',map_zero])
      simpa only [hz,mul_zero,add_zero,Submodule.subtype_apply] using hs a h₁ h₂)).1
  rw [Submodule.finrank_map_subtype_eq] at hh
  have hr := R.finrank_range_add_finrank_ker
  have hl := L.finrank_range_add_finrank_ker
  have hc := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker R) A
  rw [hA.sup_eq_top,hA.inf_eq_bot,finrank_top,finrank_bot,add_zero] at hc
  have hdim : finrank 𝔽 ((LinearMap.ker L) ⊔ A : Submodule 𝔽 K) + finrank 𝔽 B =
      finrank 𝔽 (LinearMap.ker L) + finrank 𝔽 A := Submodule.finrank_sup_add_finrank_inf_eq _ _
  have hle := Submodule.finrank_le ((LinearMap.ker L) ⊔ A : Submodule 𝔽 K)
  omega

variable {a b : J → E} {t : J → ℝ}

omit [Fintype E] [DecidableEq E] in
/-- Keep each satisfied test. Each other change saves three
times the absolute value of the coefficient. -/
theorem signed_saving {y : E → Bool} {z : E → 𝔽}
    (hs : ∀ j, t j ≠ 0 → (0 < t j ↔ y (a j) ≠ y (b j)) → z (a j) = z (b j)) :
    let y' e := y e ^^ decide (z e = 1)
    (∑ j, t j * (2 - 3 * diff (y (a j)) (y (b j)))) -
      (∑ j, t j * (2 - 3 * diff (y' (a j)) (y' (b j)))) =
      3 * ∑ j, if z (a j) = z (b j) then 0 else |t j| := by
  intro y'
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases ht : t j = 0
  · simp [ht]
  by_cases he : z (a j) = z (b j)
  · simp [y',diff,he]
  rw [if_neg he]
  have hj : z (a j) ≠ z (b j) := he
  have hxor : y' (a j) = y' (b j) ↔ y (a j) ≠ y (b j) :=
    (show ∀ r s : Bool, ∀ v w : 𝔽, v ≠ w →
      ((r ^^ decide (v = 1)) = (s ^^ decide (w = 1)) ↔ r ≠ s) by decide) _ _ _ _ hj
  have hh := mt (hs j ht) hj
  by_cases he : y (a j) = y (b j)
  · have hp : 0 < t j := by simpa [he] using hh
    rw [diff,if_pos he,diff,if_neg (mt hxor.mp (not_not.mpr he)),abs_of_pos hp]
    ring
  have hp : t j ≤ 0 := not_lt.mp fun h => hh (iff_of_true h he)
  rw [diff,if_neg he,diff,if_pos (hxor.mpr he),abs_of_nonpos hp]
  ring

/-- Count the rank of the satisfied tests before the average.
The total rank counts each linear dependency only once. Positive
coefficients prefer different colors and negative ones prefer equal colors. -/
theorem BalancedTest.signed_rank (h : BalancedTest g u r s w c ρ q x F)
    (hall : Connected G univ) (hg : ∀ U, Connected G U ↔ Away g u U)
    (hP : ∀ e, e ∈ P ↔ 0 < w e)
    (hc : ∀ y, Parity g y → c y = ∑ j, t j * (2 - 3 * diff (y (a j)) (y (b j))))
    (ht : ∀ j, t j ≠ 0) (he : ∀ j, sep q x (a j) (b j) = 2/3)
    (hk : ∀ z ∈ K, Parity g (fun e => decide (z e = 1)) ∧ ∀ j, z (r j) = 0)
    (R : K →ₗ[𝔽] (J → 𝔽)) (hR : ∀ z j, R z j = 0 ↔ z.val (a j) = z.val (b j)) :
    let S (i : I) := univ.filter fun j => (0 < t j ↔ x i (a j) ≠ x i (b j))
    let L (i : I) := (LinearMap.funLeft 𝔽 𝔽 (fun j : S i => j.val)).comp R
    (∀ i, 0 < q i → finrank 𝔽 (LinearMap.range R) +
        (∑ b, repairRank G (color (x i) b) P) ≤
      repairRank G ∅ P + finrank 𝔽 (LinearMap.range (L i))) ∧
    (finrank 𝔽 (LinearMap.range R) : ℝ) + ρ * P.card ≤
      repairRank G ∅ P + (∑ i, q i * finrank 𝔽 (LinearMap.range (L i))) ∧
    3 * (∑ i, q i * finrank 𝔽 (LinearMap.range (L i))) ≤
      ∑ j, if 0 < t j then 2 else 1 := by
  intro S L
  have hrow (i) (hi : 0 < q i) : finrank 𝔽 (LinearMap.range R) +
        (∑ b, repairRank G (color (x i) b) P) ≤
      repairRank G ∅ P + finrank 𝔽 (LinearMap.range (L i)) := by
    apply h.test_rank hall hg hP hi R (S i)
    intro z hs hn
    let y e := x i e ^^ decide (z.val e = 1)
    obtain ⟨hz,hr⟩ := hk z z.property
    have hy : Parity g y := (h.even i).xor hz
    refine ⟨hy,?_,?_⟩
    · rw [show y ∘ r = x i ∘ r by ext j; simp [y,hr]]
    rw [hc _ hy,hc _ (h.even i)]
    have hs' := signed_saving (t := t) (y := x i) (a := a) (b := b) (z := z.val)
      (fun j _ hj => (hR z j).mp (hs j (mem_filter.mpr ⟨mem_univ _,hj⟩)))
    apply sub_pos.mp
    rw [hs']
    obtain ⟨j,hj⟩ : ∃ j, R z j ≠ 0 := Function.ne_iff.mp hn
    apply mul_pos (by norm_num)
    exact sum_pos' (fun _ _ => by split <;> simp [abs_nonneg])
      ⟨j,mem_univ _,by rw [if_neg (mt (hR z j).mpr hj)]; exact abs_pos.mpr (ht j)⟩
  refine ⟨hrow,?_,?_⟩
  · have hsum (i) :
        q i * ((finrank 𝔽 (LinearMap.range R) : ℝ) + ∑ b, (repairRank G (color (x i) b) P : ℝ)) ≤
        q i * (repairRank G ∅ P + (finrank 𝔽 (LinearMap.range (L i)) : ℝ)) := by
      rcases (h.mass.1 i).eq_or_lt with h₀|hi
      · simp [← h₀]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hrow i hi) hi.le
    have hv := sum_le_sum (s := univ) fun i _ => hsum i
    simpa only [mul_add,sum_add_distrib,← sum_mul,h.mass.2,one_mul,h.level_eq hall hg le_rfl hP]
      using hv
  have hsize (i) : finrank 𝔽 (LinearMap.range (L i)) ≤ (S i).card := by
    simpa only [finrank_pi,Fintype.card_coe] using Submodule.finrank_le (LinearMap.range (L i))
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hsize i))
      (h.mass.1 i))) (by norm_num : (0:ℝ) ≤ 3)) ?_
  have hcount (i) : q i * ((S i).card : ℝ) = ∑ j, if j ∈ S i then q i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  simp only [hcount]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hh := he j
  unfold sep rate at hh
  by_cases hj : 0 < t j
  · rw [if_pos hj]
    simp [S,hj,diff,mul_ite] at hh ⊢
    linarith only [hh]
  rw [if_neg hj]
  have hval (i) : (if j ∈ S i then q i else 0) =
      q i - q i * diff (x i (a j)) (x i (b j)) := by
    by_cases hd : x i (a j) = x i (b j) <;> simp [S,hj,hd,diff]
  simp only [hval,sum_sub_distrib,hh,h.mass.2]
  norm_num

#print axioms BalancedTest.signed_rank
end
end RailBridge.Paired
