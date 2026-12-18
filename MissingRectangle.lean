import PhaseLower

/-!
# A missing metric rectangle

Two separated groups in opposite phases price their zero-class cuts and
one additional phase cut without exceeding the integer metric.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    {d : V → V → ℕ} {p : V → Bool}

private theorem Bool.eq_of_ne_eq {a b q : Bool} (ha : a ≠ q) (hb : b ≠ q) : a = b := by
  cases a <;> cases b <;> cases q <;> simp_all

/-- Opposite remote groups force one additional subtour-cut unit. -/
theorem SubtourFeasible.missing_rectangle (hx : SubtourFeasible x)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (A B : Finset V) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hAsep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → 0 < d u v)
    (hBsep : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → 0 < d u v)
    (q : Bool) (hAq : ∀ i ∈ A, p i = q) (hBq : ∀ i ∈ B, p i ≠ q)
    (hfar : ∀ a ∈ A, ∀ b ∈ B, 3 ≤ d a b) :
    2 * ((A.card : ℝ) + B.card + 1) ≤
      objective (fun i j => (d i j : ℝ)) x := by
  classical
  let Z (a : V) := univ.filter fun i => d a i = 0
  let A₀ := univ.filter fun i => ∃ a ∈ A, d a i = 0
  let B₀ := univ.filter fun i => ∃ b ∈ B, d b i = 0
  let P := univ.filter fun i => p i = q
  let S := B₀ ∪ (P \ A₀)
  let g (i j : V) := (∑ a ∈ A, delta (Z a) i j) +
    ∑ b ∈ B, delta (Z b) i j
  have hm (a i : V) : i ∈ Z a ↔ d a i = 0 := by simp [Z]
  have hz (a i j : V) (hij : d i j = 0) : d a i = d a j := by
    have h1 := ht a i j
    have h2 := ht a j i
    rw [hs j i] at h2
    omega
  have hphase (a i : V) (hai : d a i = 0) : p i = p a := by
    have h := hp a i
    rw [hai] at h
    split at h
    · symm
      assumption
    · contradiction
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    exact hBq i hiB (hAq i hiA)
  have hA₀B₀ : Disjoint A₀ B₀ := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨_, a, haA, hai⟩ := mem_filter.mp hiA
    obtain ⟨_, b, hbB, hbi⟩ := mem_filter.mp hiB
    have hab := ht a i b
    rw [hs i b, hai, hbi] at hab
    have hf := hfar a haA b hbB
    omega
  have hAphase {i : V} (hi : i ∈ A₀) : p i = q := by
    obtain ⟨_, a, haA, hai⟩ := mem_filter.mp hi
    exact (hphase a i hai).trans (hAq a haA)
  have hBphase {i : V} (hi : i ∈ B₀) : p i ≠ q := by
    obtain ⟨_, b, hbB, hbi⟩ := mem_filter.mp hi
    rw [hphase b i hbi]
    exact hBq b hbB
  have hAS {i : V} (hi : i ∈ A₀) : i ∉ S := by
    have hiB : i ∉ B₀ := fun h => Finset.disjoint_left.mp hA₀B₀ hi h
    simp [S, hi, hiB, P, hAphase hi]
  have hBS {i : V} (hi : i ∈ B₀) : i ∈ S := by simp [S, hi]
  have hAcard (i : V) : (A.filter fun a => d a i = 0).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨haA, hai⟩ := mem_filter.mp ha
    obtain ⟨hbA, hbi⟩ := mem_filter.mp hb
    by_contra hne
    have h := ht a i b
    rw [hs i b, hai, hbi] at h
    exact (hAsep a haA b hbA hne).ne' (Nat.eq_zero_of_le_zero h)
  have hBcard (i : V) : (B.filter fun b => d b i = 0).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨haB, hai⟩ := mem_filter.mp ha
    obtain ⟨hbB, hbi⟩ := mem_filter.mp hb
    by_contra hne
    have h := ht a i b
    rw [hs i b, hai, hbi] at h
    exact (hBsep a haB b hbB hne).ne' (Nat.eq_zero_of_le_zero h)
  have hclass (i : V) :
      (A.filter fun a => d a i = 0).card + (B.filter fun b => d b i = 0).card ≤ 1 := by
    have ha := hAcard i
    have hb := hBcard i
    have hnot : ¬(0 < (A.filter fun a => d a i = 0).card ∧
        0 < (B.filter fun b => d b i = 0).card) := by
      rintro ⟨hap, hbp⟩
      obtain ⟨a, ha'⟩ := card_pos.mp hap
      obtain ⟨b, hb'⟩ := card_pos.mp hbp
      have hai := (mem_filter.mp ha').2
      have hbi := (mem_filter.mp hb').2
      have h := ht a i b
      rw [hs i b, hai, hbi] at h
      have hf := hfar a (mem_filter.mp ha').1 b (mem_filter.mp hb').1
      omega
    omega
  have hApos (i : V) : 0 < (A.filter fun a => d a i = 0).card ↔ i ∈ A₀ := by
    rw [card_pos]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨haA, hai⟩ := mem_filter.mp ha
      rw [show A₀ = univ.filter fun i => ∃ a ∈ A, d a i = 0 by rfl, mem_filter]
      exact ⟨mem_univ i, a, haA, hai⟩
    · intro hi
      obtain ⟨_, a, haA, hai⟩ := mem_filter.mp hi
      exact ⟨a, mem_filter.mpr ⟨haA, hai⟩⟩
  have hBpos (i : V) : 0 < (B.filter fun b => d b i = 0).card ↔ i ∈ B₀ := by
    rw [card_pos]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨hbB, hbi⟩ := mem_filter.mp hb
      rw [show B₀ = univ.filter fun i => ∃ b ∈ B, d b i = 0 by rfl, mem_filter]
      exact ⟨mem_univ i, b, hbB, hbi⟩
    · intro hi
      obtain ⟨_, b, hbB, hbi⟩ := mem_filter.mp hi
      exact ⟨b, mem_filter.mpr ⟨hbB, hbi⟩⟩
  have hcross {i j : V} (hi : i ∈ A₀) (hj : j ∈ B₀) : 3 ≤ d i j := by
    obtain ⟨_, a, haA, hai⟩ := mem_filter.mp hi
    obtain ⟨_, b, hbB, hbj⟩ := mem_filter.mp hj
    have h1 := ht a i b
    have h2 := ht i j b
    rw [hs j b, hbj] at h2
    have hf := hfar a haA b hbB
    omega
  have hsame_phase {i j : V} (hij : d i j ≠ 0) (hpij : p i = p j) : 2 ≤ d i j := by
    have h := hp i j
    rw [if_pos hpij] at h
    have hpos := Nat.pos_of_ne_zero hij
    omega
  have hSunmarked {i : V} (hiA : i ∉ A₀) (hiB : i ∉ B₀) :
      (i ∈ S ↔ p i = q) := by
    simp [S, P, hiA, hiB]
  have hZproperA (a : V) (ha : a ∈ A) : Z a ≠ univ := by
    obtain ⟨b, hb⟩ := hBn
    intro hZ
    have : d a b = 0 := (hm a b).mp (by rw [hZ]; simp)
    have := hfar a ha b hb
    omega
  have hZproperB (b : V) (hb : b ∈ B) : Z b ≠ univ := by
    obtain ⟨a, ha⟩ := hAn
    intro hZ
    have : d b a = 0 := (hm b a).mp (by rw [hZ]; simp)
    have hf := hfar a ha b hb
    rw [hs a b, this] at hf
    omega
  have hcuts : 2 * ((A.card : ℝ) + B.card) ≤ objective g x := by
    dsimp only [g]
    rw [objective_add, objective_sum x A (fun a => delta (Z a)),
      objective_sum x B (fun b => delta (Z b))]
    have hca : 2 * (A.card : ℝ) ≤ ∑ a ∈ A, objective (delta (Z a)) x := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro a ha
      rw [objective_delta hx.symm]
      exact hx.subtour (Z a) ⟨a, (hm a a).mpr (hd a)⟩ (hZproperA a ha)
    have hcb : 2 * (B.card : ℝ) ≤ ∑ b ∈ B, objective (delta (Z b)) x := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro b hb
      rw [objective_delta hx.symm]
      exact hx.subtour (Z b) ⟨b, (hm b b).mpr (hd b)⟩ (hZproperB b hb)
    linarith
  have hSn : S.Nonempty := by
    obtain ⟨b, hb⟩ := hBn
    refine ⟨b, hBS ?_⟩
    rw [show B₀ = univ.filter fun i => ∃ b ∈ B, d b i = 0 by rfl, mem_filter]
    exact ⟨mem_univ b, b, hb, hd b⟩
  have hSp : S ≠ univ := by
    obtain ⟨a, ha⟩ := hAn
    intro hS
    have ha0 : a ∈ A₀ := by
      rw [show A₀ = univ.filter fun i => ∃ a ∈ A, d a i = 0 by rfl, mem_filter]
      exact ⟨mem_univ a, a, ha, hd a⟩
    exact hAS ha0 (by rw [hS]; simp)
  have hScut : 2 ≤ objective (delta S) x := by
    rw [objective_delta hx.symm]
    exact hx.subtour S hSn hSp
  have hbase : 2 * ((A.card : ℝ) + B.card + 1) ≤
      objective g x + objective (delta S) x := by linarith
  refine hbase.trans ?_
  rw [← objective_add]
  apply HalfCuts.objective_mono hx
  intro i j
  change g i j + delta S i j ≤ (d i j : ℝ)
  by_cases hij : d i j = 0
  · have hAi : ∀ a ∈ A, d a i = 0 ↔ d a j = 0 := fun a _ => by
      rw [hz a i j hij]
    have hBi : ∀ b ∈ B, d b i = 0 ↔ d b j = 0 := fun b _ => by
      rw [hz b i j hij]
    have hAeq : i ∈ A₀ ↔ j ∈ A₀ := by
      simp only [A₀, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, hzero⟩
        exact ⟨a, ha, (hAi a ha).mp hzero⟩
      · rintro ⟨a, ha, hzero⟩
        exact ⟨a, ha, (hAi a ha).mpr hzero⟩
    have hBeq : i ∈ B₀ ↔ j ∈ B₀ := by
      simp only [B₀, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨b, hb, hzero⟩
        exact ⟨b, hb, (hBi b hb).mp hzero⟩
      · rintro ⟨b, hb, hzero⟩
        exact ⟨b, hb, (hBi b hb).mpr hzero⟩
    have hpeq : p i = p j := (hphase i j hij).symm
    have hSeq : i ∈ S ↔ j ∈ S := by
      simp only [S, mem_union, mem_sdiff, P, mem_filter, mem_univ, true_and]
      aesop
    simp only [g]
    have hzA : ∀ a ∈ A, delta (Z a) i j = 0 := by
      intro a ha
      simp [delta, hm, hAi a ha]
    have hzB : ∀ b ∈ B, delta (Z b) i j = 0 := by
      intro b hb
      simp [delta, hm, hBi b hb]
    rw [sum_eq_zero hzA, sum_eq_zero hzB]
    simp [delta, hSeq, hij]
  · let C (v : V) := (A.filter fun a => d a v = 0).card +
      (B.filter fun b => d b v = 0).card
    have hCle (v : V) : C v ≤ 1 := hclass v
    have hg : g i j ≤ (((C i + C j : ℕ) : ℝ)) := by
      have hga : (∑ a ∈ A, delta (Z a) i j) ≤
          (((A.filter fun a => d a i = 0).card +
            (A.filter fun a => d a j = 0).card : ℕ) : ℝ) := by
        push_cast
        simp only [← sum_boole, ← sum_add_distrib]
        apply sum_le_sum
        intro a ha
        by_cases hai : d a i = 0 <;> by_cases haj : d a j = 0 <;>
          simp [delta, hm, hai, haj]
      have hgb : (∑ b ∈ B, delta (Z b) i j) ≤
          (((B.filter fun b => d b i = 0).card +
            (B.filter fun b => d b j = 0).card : ℕ) : ℝ) := by
        push_cast
        simp only [← sum_boole, ← sum_add_distrib]
        apply sum_le_sum
        intro b hb
        by_cases hbi : d b i = 0 <;> by_cases hbj : d b j = 0 <;>
          simp [delta, hm, hbi, hbj]
      calc
        g i j = (∑ a ∈ A, delta (Z a) i j) + ∑ b ∈ B, delta (Z b) i j := rfl
        _ ≤ (((A.filter fun a => d a i = 0).card +
              (A.filter fun a => d a j = 0).card : ℕ) : ℝ) +
            (((B.filter fun b => d b i = 0).card +
              (B.filter fun b => d b j = 0).card : ℕ) : ℝ) := add_le_add hga hgb
        _ = ((C i + C j : ℕ) : ℝ) := by
          dsimp only [C]
          push_cast
          ring
    have hC0 (v : V) (hv : ¬(v ∈ A₀ ∨ v ∈ B₀)) : C v = 0 := by
      have hvA : v ∉ A₀ := fun h => hv (Or.inl h)
      have hvB : v ∉ B₀ := fun h => hv (Or.inr h)
      have ha0 : (A.filter fun a => d a v = 0).card = 0 :=
        Nat.eq_zero_of_not_pos (mt (hApos v).mp hvA)
      have hb0 : (B.filter fun b => d b v = 0).card = 0 :=
        Nat.eq_zero_of_not_pos (mt (hBpos v).mp hvB)
      simp [C, ha0, hb0]
    have hC1 (v : V) (hv : v ∈ A₀ ∨ v ∈ B₀) : C v = 1 := by
      have hpv : 0 < C v := by
        rcases hv with hvA | hvB
        · have := (hApos v).mpr hvA
          dsimp only [C]
          omega
        · have := (hBpos v).mpr hvB
          dsimp only [C]
          omega
      have hvle := hCle v
      omega
    have hdelta_one (hδ : delta S i j ≠ 0) : delta S i j = 1 := by
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;>
        simp [delta, hiS, hjS] at hδ ⊢
    have hmarked_lower (hi : i ∈ A₀ ∨ i ∈ B₀) (hj : j ∈ A₀ ∨ j ∈ B₀) :
        2 ≤ d i j := by
      rcases hi with hiA | hiB <;> rcases hj with hjA | hjB
      · exact hsame_phase hij ((hAphase hiA).trans (hAphase hjA).symm)
      · exact (show 2 ≤ 3 by omega).trans (hcross hiA hjB)
      · rw [hs]
        exact (show 2 ≤ 3 by omega).trans (hcross hjA hiB)
      · have hpij : p i = p j := Bool.eq_of_ne_eq (hBphase hiB) (hBphase hjB)
        exact hsame_phase hij hpij
    have hmarked_far (hi : i ∈ A₀ ∨ i ∈ B₀) (hj : j ∈ A₀ ∨ j ∈ B₀)
        (hδ : delta S i j ≠ 0) : 3 ≤ d i j := by
      rcases hi with hiA | hiB <;> rcases hj with hjA | hjB
      · exfalso
        apply hδ
        simp [delta, hAS hiA, hAS hjA]
      · exact hcross hiA hjB
      · rw [hs]
        exact hcross hjA hiB
      · exfalso
        apply hδ
        simp [delta, hBS hiB, hBS hjB]
    have hone_lower (hi : i ∈ A₀ ∨ i ∈ B₀) (hj : ¬(j ∈ A₀ ∨ j ∈ B₀))
        (hδ : delta S i j ≠ 0) : 2 ≤ d i j := by
      have hjA : j ∉ A₀ := fun h => hj (Or.inl h)
      have hjB : j ∉ B₀ := fun h => hj (Or.inr h)
      rcases hi with hiA | hiB
      · have hiS := hAS hiA
        have hjS : j ∈ S := by
          by_cases h : j ∈ S
          · exact h
          · exfalso
            exact hδ (by simp [delta, hiS, h])
        have hpj := (hSunmarked hjA hjB).mp hjS
        exact hsame_phase hij ((hAphase hiA).trans hpj.symm)
      · have hiS := hBS hiB
        have hjS : j ∉ S := by
          intro h
          exact hδ (by simp [delta, hiS, h])
        have hpj : p j ≠ q := by
          intro hpjq
          exact hjS ((hSunmarked hjA hjB).mpr hpjq)
        have hpij : p i = p j := Bool.eq_of_ne_eq (hBphase hiB) hpj
        exact hsame_phase hij hpij
    have hone_lower' (hi : ¬(i ∈ A₀ ∨ i ∈ B₀)) (hj : j ∈ A₀ ∨ j ∈ B₀)
        (hδ : delta S i j ≠ 0) : 2 ≤ d i j := by
      have hiA : i ∉ A₀ := fun h => hi (Or.inl h)
      have hiB : i ∉ B₀ := fun h => hi (Or.inr h)
      rcases hj with hjA | hjB
      · have hjS := hAS hjA
        have hiS : i ∈ S := by
          by_cases h : i ∈ S
          · exact h
          · exfalso
            exact hδ (by simp [delta, hjS, h])
        have hpi := (hSunmarked hiA hiB).mp hiS
        exact hsame_phase hij (hpi.trans (hAphase hjA).symm)
      · have hjS := hBS hjB
        have hiS : i ∉ S := by
          intro h
          exact hδ (by simp [delta, hjS, h])
        have hpi : p i ≠ q := by
          intro hpiq
          exact hiS ((hSunmarked hiA hiB).mpr hpiq)
        exact hsame_phase hij (Bool.eq_of_ne_eq hpi (hBphase hjB))
    by_cases hi : i ∈ A₀ ∨ i ∈ B₀
    · by_cases hj : j ∈ A₀ ∨ j ∈ B₀
      · rw [hC1 i hi, hC1 j hj] at hg
        by_cases hδ : delta S i j = 0
        · have hl := hmarked_lower hi hj
          rw [hδ, add_zero]
          exact hg.trans (by exact_mod_cast hl)
        · have hl := hmarked_far hi hj hδ
          rw [hdelta_one hδ]
          norm_num at hg ⊢
          have hlr : (3 : ℝ) ≤ d i j := by exact_mod_cast hl
          linarith
      · rw [hC1 i hi, hC0 j hj] at hg
        by_cases hδ : delta S i j = 0
        · rw [hδ, add_zero]
          exact hg.trans (by exact_mod_cast Nat.pos_of_ne_zero hij)
        · have hl := hone_lower hi hj hδ
          rw [hdelta_one hδ]
          norm_num at hg ⊢
          have hlr : (2 : ℝ) ≤ d i j := by exact_mod_cast hl
          linarith
    · by_cases hj : j ∈ A₀ ∨ j ∈ B₀
      · rw [hC0 i hi, hC1 j hj] at hg
        by_cases hδ : delta S i j = 0
        · rw [hδ, add_zero]
          exact hg.trans (by exact_mod_cast Nat.pos_of_ne_zero hij)
        · have hl := hone_lower' hi hj hδ
          rw [hdelta_one hδ]
          norm_num at hg ⊢
          have hlr : (2 : ℝ) ≤ d i j := by exact_mod_cast hl
          linarith
      · rw [hC0 i hi, hC0 j hj] at hg
        norm_num at hg
        have hδle : delta S i j ≤ 1 := by
          unfold delta
          split_ifs <;> norm_num
        have hpos : (1 : ℝ) ≤ d i j := by exact_mod_cast Nat.pos_of_ne_zero hij
        linarith

#print axioms SubtourFeasible.missing_rectangle
end
end FractionalCuts
