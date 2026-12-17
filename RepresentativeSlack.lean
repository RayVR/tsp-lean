import RepresentativePaths

/-!
Representative path prices decompose the total price of a cyclic order.
-/

namespace OrderedCycle

open Finset PathSplitSquares

noncomputable section

variable {V W Ω : Type*} [Fintype V] [Fintype W]

private abbrev segment (f : V → ℕ) (a b u : V) : Prop :=
  u = a ∨ Between (f a) (f u) (f b)

private theorem between_rotate (a b c : ℕ) : Between a b c ↔ Between b c a := by
  simp only [Between]
  tauto

private theorem between_chain_left {a u b z : ℕ}
    (hu : Between a u b) (hz : Between a b z) : Between z a u := by
  simp only [Between] at hu hz ⊢
  omega

private theorem between_chain_right {a z b u : ℕ}
    (hz : Between a z b) (hu : Between a b u) : Between z b u := by
  simp only [Between] at hz hu ⊢
  omega

omit [Fintype V] in
private theorem segment_change [DecidableEq V] (f : V → ℕ) (hf : Function.Injective f)
    {a b z u : V} (hab : a ≠ b) (hzu : next f z u) :
    ((if segment f a b u then 1 else 0) : ℝ) -
        (if segment f a b z then 1 else 0) =
      if u = a then 1 else if u = b then -1 else 0 := by
  classical
  have hfab : f a ≠ f b := fun h ↦ hab (hf h)
  by_cases hua : u = a
  · subst u
    have hza : z ≠ a := hzu.1
    have hzout : ¬Between (f a) (f z) (f b) := by
      intro hz
      apply hzu.2 b
      exact (between_rotate (f a) (f z) (f b)).1 hz
    simp [segment,hab,hza,hzout]
  · by_cases hub : u = b
    · subst u
      have hzb : z ≠ b := hzu.1
      have hzin : segment f a b z := by
        by_cases hza : z = a
        · exact Or.inl hza
        · right
          have hfaz : f a ≠ f z := fun h ↦ hza (hf h).symm
          have hfzb : f z ≠ f b := fun h ↦ hzb (hf h)
          rcases between_trichotomy hfaz hfab hfzb with hz|hz
          · exact hz
          · exfalso
            apply hzu.2 a
            exact (between_rotate (f b) (f z) (f a)).1
              ((between_rotate (f a) (f b) (f z)).1 hz)
      have hbout : ¬segment f a b b := by
        intro h
        rcases h with h|h
        · exact hab h.symm
        · simp only [Between] at h
          omega
      rw [if_neg hbout,if_pos hzin,if_neg hua,if_pos rfl]
      norm_num
    · by_cases hza : z = a
      · subst z
        have huin : segment f a b u := by
          right
          have hfau : f a ≠ f u := fun h ↦ hua (hf h).symm
          have hfub : f u ≠ f b := fun h ↦ hub (hf h)
          rcases between_trichotomy hfau hfab hfub with hu|hu
          · exact hu
          · exact (hzu.2 b hu).elim
        rw [if_pos huin,if_pos (show segment f a b a from Or.inl rfl),if_neg hua,if_neg hub]
        norm_num
      · by_cases hzb : z = b
        · subst z
          have huout : ¬segment f a b u := by
            intro hu
            rcases hu with hu|hu
            · exact hua hu
            · apply hzu.2 a
              exact (between_rotate (f u) (f b) (f a)).1
                ((between_rotate (f a) (f u) (f b)).1 hu)
          have hbout : ¬segment f a b b := by
            intro h
            rcases h with h|h
            · exact hab h.symm
            · simp only [Between] at h
              omega
          rw [if_neg huout,if_neg hbout,if_neg hua,if_neg hub]
          norm_num
        · have hiff : Between (f a) (f u) (f b) ↔ Between (f a) (f z) (f b) := by
            have hfaz : f a ≠ f z := fun h ↦ hza (hf h.symm)
            have hfzb : f z ≠ f b := fun h ↦ hzb (hf h)
            have hfau : f a ≠ f u := fun h ↦ hua (hf h).symm
            have hfub : f u ≠ f b := fun h ↦ hub (hf h)
            constructor
            · intro hu
              by_cases hz : Between (f a) (f z) (f b)
              · exact hz
              · exfalso
                have habz : Between (f a) (f b) (f z) :=
                  (between_trichotomy hfaz hfab hfzb).resolve_left hz
                exact hzu.2 a (between_chain_left hu habz)
            · intro hz
              by_cases hu : Between (f a) (f u) (f b)
              · exact hu
              · exfalso
                have habu : Between (f a) (f b) (f u) :=
                  (between_trichotomy hfau hfab hfub).resolve_left hu
                exact hzu.2 b (between_chain_right hz habu)
          simp only [segment,hua,hub,hza,hzb,false_or,if_false]
          rw [hiff]
          simp

private theorem p_out_sum [LinearOrder V]
    (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → ℕ) (hf : ∀ ω, Function.Injective (f ω))
    (a b u : V) (ω : Ω) :
    ∑ v : V, p f a b u v ω = if segment (f ω) a b u then 1 else 0 := by
  classical
  by_cases hu : u = a ∨ Between (f ω a) (f ω u) (f ω b)
  · simp [p,hu,x_row_sum hcard f hf u ω,segment]
  · simp [p,hu,segment]

private theorem p_in_sum [LinearOrder V]
    (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → ℕ) (hf : ∀ ω, Function.Injective (f ω))
    (a b u : V) (ω : Ω) :
    ∑ v : V, p f a b v u ω = if segment (f ω) a b (Classical.choose
      (exists_prev hcard (f ω) u)) then 1 else 0 := by
  classical
  let z := Classical.choose (exists_prev hcard (f ω) u)
  have hz : next (f ω) z u := Classical.choose_spec (exists_prev hcard (f ω) u)
  rw [sum_eq_single z]
  · by_cases hs : z = a ∨ Between (f ω a) (f ω z) (f ω b)
    · simp [p,hs,x,hz,z,segment]
    · simp [p,hs,z,segment]
  · intro w _ hwz
    simp only [p]
    split_ifs
    · simp only [x]
      split_ifs with hw
      · exact (hwz (prev_unique (f ω) (hf ω) hw hz)).elim
      · rfl
    · rfl
  · simp

private theorem p_divergence [LinearOrder V]
    (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → ℕ) (hf : ∀ ω, Function.Injective (f ω))
    {a b : V} (hab : a ≠ b) (ω : Ω) (u : V) :
    divergence (p f a b) u ω = if u = a then 1 else if u = b then -1 else 0 := by
  let z := Classical.choose (exists_prev hcard (f ω) u)
  have hz : next (f ω) z u := Classical.choose_spec (exists_prev hcard (f ω) u)
  unfold divergence
  rw [p_out_sum hcard f hf a b u ω,p_in_sum hcard f hf a b u ω]
  exact segment_change (f ω) (hf ω) hab hz

private theorem potential_path [LinearOrder V]
    (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → ℕ) (hf : ∀ ω, Function.Injective (f ω))
    {a b : V} (hab : a ≠ b) (q : V → ℝ) (ω : Ω) :
    ∑ u : V, ∑ v : V, (q u - q v) * p f a b u v ω = q a - q b := by
  have hswap : (∑ u : V, ∑ v : V, q v * p f a b u v ω) =
      ∑ u : V, ∑ v : V, q u * p f a b v u ω := by
    rw [sum_comm]
  calc
    _ = ∑ u : V, q u * divergence (p f a b) u ω := by
      unfold divergence
      simp only [mul_sub,sub_mul,sum_sub_distrib,mul_sum]
      rw [hswap]
    _ = _ := by
      simp_rw [p_divergence hcard f hf hab ω]
      calc
        (∑ u : V, q u * if u = a then 1 else if u = b then -1 else 0) =
            ∑ u : V, ((if u = a then q a else 0) +
              (if u = b then -q b else 0)) := by
          apply sum_congr rfl
          intro u _
          by_cases hua : u = a <;> by_cases hub : u = b <;> simp_all
        _ = q a - q b := by
          rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
          simp only [mem_univ,if_true]
          ring

/-- Representative path slacks give the exact full-cycle price difference. -/
theorem slack_identity [LinearOrder W]
    (f : Ω → V → ℕ) (hf : ∀ ω, Function.Injective (f ω))
    (e : W ↪ V) (hcard : 2 ≤ Fintype.card W)
    (c : V → V → ℝ) (hc : ∀ u, c u u = 0)
    (B : ℝ) (ω : Ω) :
    (∑ u : V, ∑ v : V, c u v * x f u v ω) - B =
      (∑ i : W, ∑ j : W, c (e i) (e j) *
        x (fun ω i ↦ f ω (e i)) i j ω) - B +
      ∑ z : W × W, ∑ u : V, ∑ v : V,
        (c u v + c (e z.1) u - c (e z.1) v) *
          (x (fun ω i ↦ f ω (e i)) z.1 z.2 ω *
            p f (e z.1) (e z.2) u v ω) := by
  classical
  let f' : Ω → W → ℕ := fun ω i ↦ f ω (e i)
  have hf' : ∀ ω, Function.Injective (f' ω) := fun ω ↦ (hf ω).comp e.injective
  have hV : 2 ≤ Fintype.card V := by
    have he := Fintype.card_le_of_injective e e.injective
    omega
  letI : LinearOrder V := LinearOrder.lift' (f ω) (hf ω)
  have hpartition :
      (∑ u : V, ∑ v : V, c u v * x f u v ω) =
        ∑ z : W × W, ∑ u : V, ∑ v : V,
          c u v * (x f' z.1 z.2 ω * p f (e z.1) (e z.2) u v ω) := by
    simp_rw [sum_representative_paths f hf e hcard]
    simp_rw [mul_sum]
    calc
      (∑ u : V, ∑ v : V, ∑ z : W × W,
          c u v * (x (fun ω i ↦ f ω (e i)) z.1 z.2 ω *
            p f (e z.1) (e z.2) u v ω)) =
          ∑ u : V, ∑ z : W × W, ∑ v : V,
            c u v * (x f' z.1 z.2 ω * p f (e z.1) (e z.2) u v ω) := by
        apply sum_congr rfl
        intro u _
        rw [sum_comm]
      _ = _ := by rw [sum_comm]
  have hpotential (z : W × W) :
      (∑ u : V, ∑ v : V,
        (c (e z.1) u - c (e z.1) v) *
          (x f' z.1 z.2 ω * p f (e z.1) (e z.2) u v ω)) =
        -c (e z.1) (e z.2) * x f' z.1 z.2 ω := by
    by_cases hz : next (f' ω) z.1 z.2
    · have hne : e z.1 ≠ e z.2 := fun h ↦ hz.1 (e.injective h)
      have hp := potential_path hV f hf hne (fun u ↦ c (e z.1) u) ω
      dsimp only [f'] at hz ⊢
      simp only [x,hz,if_true,one_mul]
      rw [hp,hc]
      ring
    · dsimp only [f'] at hz ⊢
      simp [x,hz]
  have hslack (z : W × W) :
      (∑ u : V, ∑ v : V,
        (c u v + c (e z.1) u - c (e z.1) v) *
          (x f' z.1 z.2 ω * p f (e z.1) (e z.2) u v ω)) =
        (∑ u : V, ∑ v : V,
          c u v * (x f' z.1 z.2 ω * p f (e z.1) (e z.2) u v ω)) -
          c (e z.1) (e z.2) * x f' z.1 z.2 ω := by
    calc
      _ = (∑ u : V, ∑ v : V,
            c u v * (x f' z.1 z.2 ω * p f (e z.1) (e z.2) u v ω)) +
          ∑ u : V, ∑ v : V,
            (c (e z.1) u - c (e z.1) v) *
              (x f' z.1 z.2 ω * p f (e z.1) (e z.2) u v ω) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro u _
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [hpotential]; ring
  change (∑ u : V, ∑ v : V, c u v * x f u v ω) - B =
    (∑ i : W, ∑ j : W, c (e i) (e j) * x f' i j ω) - B +
      ∑ z : W × W, ∑ u : V, ∑ v : V,
        (c u v + c (e z.1) u - c (e z.1) v) *
          (x f' z.1 z.2 ω * p f (e z.1) (e z.2) u v ω)
  have hrep : (∑ i : W, ∑ j : W, c (e i) (e j) * x f' i j ω) =
      ∑ z : W × W, c (e z.1) (e z.2) * x f' z.1 z.2 ω := by
    rw [Fintype.sum_prod_type]
  rw [hpartition]
  simp_rw [hslack]
  rw [sum_sub_distrib,hrep]
  dsimp only [f']
  ring

#print axioms slack_identity

end

end OrderedCycle
