import OrderedCycle

/-!
Cyclic order paths give the splitters for the standard symmetric relaxation.
-/

namespace OrderedCycle

open Finset PathSplitSquares

noncomputable section

variable {Ω V K : Type*} [Fintype V] [LinearOrder V] [LinearOrder K]

private abbrev segment (f : V → K) (a b u : V) : Prop :=
  u = a ∨ Between (f a) (f u) (f b)

private noncomputable instance segmentDecidable (f : V → K) (a b u : V) :
    Decidable (segment f a b u) := Classical.propDecidable _

theorem x_row_sum (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : ∀ ω, Function.Injective (f ω)) (u : V) (ω : Ω) :
    ∑ v : V, x f u v ω = 1 := by
  obtain ⟨v,hv⟩ := exists_next hcard (f ω) u
  rw [sum_eq_single v]
  · simp [x,hv]
  · intro w _ hwv
    simp only [x]
    split_ifs with hw
    · exact (hwv (next_unique (f ω) (hf ω) hw hv)).elim
    · rfl
  · simp

private theorem x_col_sum (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : ∀ ω, Function.Injective (f ω)) (u : V) (ω : Ω) :
    ∑ v : V, x f v u ω = 1 := by
  obtain ⟨v,hv⟩ := exists_prev hcard (f ω) u
  rw [sum_eq_single v]
  · simp [x,hv]
  · intro w _ hwv
    simp only [x]
    split_ifs with hw
    · exact (hwv (prev_unique (f ω) (hf ω) hw hv)).elim
    · rfl
  · simp

private theorem between_rotate (a b c : K) : Between a b c ↔ Between b c a := by
  simp only [Between]
  tauto

private theorem between_chain_left {a u b z : K}
    (hu : Between a u b) (hz : Between a b z) : Between z a u := by
  simp only [Between] at hu hz ⊢
  aesop (add safe forward lt_trans)

private theorem between_chain_right {a z b u : K}
    (hz : Between a z b) (hu : Between a b u) : Between z b u := by
  simp only [Between] at hz hu ⊢
  aesop (add safe forward lt_trans)

omit [Fintype V] in
private theorem segment_change (f : V → K) (hf : Function.Injective f)
    {a b z u : V} (hab : a ≠ b) (hzu : next f z u) :
    ((if segment f a b u then 1 else 0) : ℝ) -
        (if segment f a b z then 1 else 0) =
      if u = a then 1 else if u = b then -1 else 0 := by
  classical
  have hfab : f a ≠ f b := fun h => hab (hf h)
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
          have hfaz : f a ≠ f z := fun h => hza (hf h).symm
          have hfzb : f z ≠ f b := fun h => hzb (hf h)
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
          rcases h with h|h|h
          · exact (lt_irrefl _ h.2)
          · exact (lt_irrefl _ h.1)
          · exact (not_lt_of_ge h.1.le) h.2
      rw [if_neg hbout,if_pos hzin,if_neg hua,if_pos rfl]
      norm_num
    · by_cases hza : z = a
      · subst z
        have huin : segment f a b u := by
          right
          have hfau : f a ≠ f u := fun h => hua (hf h).symm
          have hfub : f u ≠ f b := fun h => hub (hf h)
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
              rcases h with h|h|h
              · exact (lt_irrefl _ h.2)
              · exact (lt_irrefl _ h.1)
              · exact (not_lt_of_ge h.1.le) h.2
          rw [if_neg huout,if_neg hbout,if_neg hua,if_neg hub]
          norm_num
        · have hiff : Between (f a) (f u) (f b) ↔ Between (f a) (f z) (f b) := by
            have hfaz : f a ≠ f z := fun h => hza (hf h.symm)
            have hfzb : f z ≠ f b := fun h => hzb (hf h)
            have hfau : f a ≠ f u := fun h => hua (hf h).symm
            have hfub : f u ≠ f b := fun h => hub (hf h)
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

private theorem p_out_sum (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : ∀ ω, Function.Injective (f ω))
    (a b u : V) (ω : Ω) :
    ∑ v : V, p f a b u v ω = if segment (f ω) a b u then 1 else 0 := by
  classical
  by_cases hu : u = a ∨ Between (f ω a) (f ω u) (f ω b)
  · simp [p,hu,x_row_sum hcard f hf u ω,segment]
  · simp [p,hu,segment]

private theorem p_in_sum (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : ∀ ω, Function.Injective (f ω))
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

private theorem p_divergence (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : ∀ ω, Function.Injective (f ω))
    {a b : V} (hab : a ≠ b) (ω : Ω) (u : V) :
    divergence (p f a b) u ω = if u = a then 1 else if u = b then -1 else 0 := by
  let z := Classical.choose (exists_prev hcard (f ω) u)
  have hz : next (f ω) z u := Classical.choose_spec (exists_prev hcard (f ω) u)
  unfold divergence
  rw [p_out_sum hcard f hf a b u ω, p_in_sum hcard f hf a b u ω]
  exact segment_change (f ω) (hf ω) hab hz

omit [Fintype V] [LinearOrder V] in
private theorem x_bool (f : Ω → V → K) (u v : V) :
    x f u v * x f u v = x f u v := by
  funext ω
  simp only [Pi.mul_apply]
  by_cases h : next (f ω) u v <;> simp [x,h]

omit [Fintype V] [LinearOrder V] in
private theorem p_bool (f : Ω → V → K) (a b u v : V) :
    p f a b u v * p f a b u v = p f a b u v := by
  classical
  funext ω
  simp only [Pi.mul_apply]
  by_cases hs : u = a ∨ Between (f ω a) (f ω u) (f ω b)
  · simpa [p,hs] using congrFun (x_bool f u v) ω
  · simp [p,hs]

omit [Fintype V] [LinearOrder V] in
private theorem x_sub_p_bool (f : Ω → V → K) (a b u v : V) :
    (x f u v - p f a b u v) * (x f u v - p f a b u v) =
      x f u v - p f a b u v := by
  classical
  funext ω
  simp only [Pi.mul_apply,Pi.sub_apply]
  by_cases hs : u = a ∨ Between (f ω a) (f ω u) (f ω b)
  · simp [p,hs]
  · simpa [p,hs] using congrFun (x_bool f u v) ω

private theorem x_divergence (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : ∀ ω, Function.Injective (f ω)) (ω : Ω) (u : V) :
    divergence (x f) u ω = 0 := by
  unfold divergence
  rw [x_row_sum hcard f hf u ω, x_col_sum hcard f hf u ω]
  norm_num

private theorem x_sub_p_divergence (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : ∀ ω, Function.Injective (f ω))
    {a b : V} (hab : a ≠ b) (ω : Ω) (u : V) :
    divergence (fun u v => x f u v - p f a b u v) u ω =
      if u = a then -1 else if u = b then 1 else 0 := by
  unfold divergence
  simp only [Pi.sub_apply, sum_sub_distrib]
  have hx := x_divergence hcard f hf ω u
  have hp := p_divergence hcard f hf hab ω u
  unfold divergence at hx hp
  split_ifs at hp ⊢ <;> linarith

private theorem edge_bool (hcard : 3 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : ∀ ω, Function.Injective (f ω))
    (e : StandardSA.Edge V) :
    PathSplitLift.edgeValue (x f) e * PathSplitLift.edgeValue (x f) e =
      PathSplitLift.edgeValue (x f) e := by
  funext ω
  unfold PathSplitLift.edgeValue
  simp only [Pi.add_apply,Pi.mul_apply,x]
  split_ifs with huv hvu
  · exact (not_next_reverse hcard (f ω) (hf ω) huv hvu).elim
  all_goals norm_num

private theorem degree_two (hcard : 3 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : ∀ ω, Function.Injective (f ω)) (i : V) :
    ∑ e ∈ StandardSOS.incidentEdges i, PathSplitLift.edgeValue (x f) e = fun _ => 2 := by
  funext ω
  simp only [sum_apply]
  change (∑ e ∈ StandardSOS.incidentEdges i,
    (x f e.1.1 e.1.2 ω + x f e.1.2 e.1.1 ω)) = 2
  calc
    _ = ∑ j : V, (x f i j ω + x f j i ω) :=
      StandardSOS.sum_incidentEdges
        (g := fun q : V × V => x f q.1 q.2 ω + x f q.2 q.1 ω)
        (fun j => by ring) (by simp [x,next])
    _ = 2 := by
      rw [sum_add_distrib,x_row_sum (by omega) f hf i ω,x_col_sum (by omega) f hf i ω]
      norm_num

omit [Fintype V] [LinearOrder V] in
private theorem true_false_of_nonconstant (color : V → Bool)
    (hcolor : ∃ a b, color a ≠ color b) :
    ∃ a b, color a = true ∧ color b = false := by
  obtain ⟨a,b,hab⟩ := hcolor
  cases ha : color a <;> cases hb : color b
  · exact (hab (ha.trans hb.symm)).elim
  · exact ⟨b,a,hb,ha⟩
  · exact ⟨a,b,ha,hb⟩
  · exact (hab (ha.trans hb.symm)).elim

/-- A family of cyclic orders gives a standard symmetric SOS witness. -/
theorem feasible (hcard : 3 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : ∀ ω, Function.Injective (f ω))
    (t q : ℕ) (ht : 1 ≤ t)
    (degree : DegreeSystem Ω) (mu : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hnorm : mu 1 = 1)
    (hpositive : ∀ z ∈ degree.space (q * t), 0 ≤ mu (z ^ 2))
    (hx : ∀ u v, x f u v ∈ degree.space q)
    (hp : ∀ a b, a ≠ b → ∀ u v, p f a b u v ∈ degree.space q) :
    StandardSOS.Feasible t (PathSplitLift.moments t mu (x f)) := by
  apply PathSplitLift.feasible t q ht degree mu hnorm hpositive (x f) hx
      (edge_bool hcard f hf) (degree_two hcard f hf)
  intro color hcolor
  obtain ⟨a,b,ha,hb⟩ := true_false_of_nonconstant color hcolor
  have hab : a ≠ b := fun h => by subst b; simp_all
  exact ⟨a,b,p f a b,ha,hb,hp a b hab,p_bool f a b,x_sub_p_bool f a b,
    p_divergence (by omega) f hf hab,x_sub_p_divergence (by omega) f hf hab⟩

/-- The unordered price of one cyclic order equals its directed price. -/
theorem ordered_price_eq_directed (f : Ω → V → K) (c : V → V → ℝ)
    (hc : ∀ u v, c u v = c v u) (ω : Ω) :
    (∑ e : StandardSA.Edge V,
      c e.1.1 e.1.2 * (x f e.1.1 e.1.2 ω + x f e.1.2 e.1.1 ω)) =
      ∑ u : V, ∑ v : V, c u v * x f u v ω := by
  classical
  let g : V × V → ℝ := fun q =>
    c q.1 q.2 * x f q.1 q.2 ω + c q.2 q.1 * x f q.2 q.1 ω
  have hgsymm (u v : V) : g (u,v) = g (v,u) := by
    simp only [g]
    ring
  have hgdiag (u : V) : g (u,u) = 0 := by
    simp [g,x,next]
  have hleft :
      (∑ i : V, ∑ e ∈ StandardSOS.incidentEdges i, g (StandardSA.ordered e)) =
        2 * ∑ e : StandardSA.Edge V, g (StandardSA.ordered e) := by
    simp_rw [StandardSOS.incidentEdges,sum_filter]
    rw [sum_comm]
    calc
      (∑ e : StandardSA.Edge V, ∑ i : V,
          if e.1.1 = i ∨ e.1.2 = i then g (StandardSA.ordered e) else 0) =
          ∑ e : StandardSA.Edge V, 2 * g (StandardSA.ordered e) := by
        refine sum_congr rfl fun e _ => ?_
        have hne : e.1.1 ≠ e.1.2 := e.2.ne
        calc
          (∑ i : V, if e.1.1 = i ∨ e.1.2 = i then g (StandardSA.ordered e) else 0) =
              ∑ i : V, ((if e.1.1 = i then g (StandardSA.ordered e) else 0) +
                if e.1.2 = i then g (StandardSA.ordered e) else 0) := by
            refine sum_congr rfl fun i _ => ?_
            by_cases h1 : e.1.1 = i <;> by_cases h2 : e.1.2 = i <;> simp [h1,h2]
            exact (hne (h1.trans h2.symm)).elim
          _ = 2 * g (StandardSA.ordered e) := by
            rw [sum_add_distrib]
            simp [eq_comm,two_mul]
      _ = _ := by rw [← mul_sum]
  have hright :
      (∑ i : V, ∑ e ∈ StandardSOS.incidentEdges i, g (StandardSA.ordered e)) =
        2 * ∑ u : V, ∑ v : V, c u v * x f u v ω := by
    calc
      _ = ∑ i : V, ∑ j : V, g (i,j) := by
        refine sum_congr rfl fun i _ => ?_
        exact StandardSOS.sum_incidentEdges (hgsymm · i) (hgdiag i)
      _ = (∑ i : V, ∑ j : V, c i j * x f i j ω) +
          ∑ i : V, ∑ j : V, c j i * x f j i ω := by
        simp only [g,sum_add_distrib]
      _ = 2 * ∑ i : V, ∑ j : V, c i j * x f i j ω := by
        rw [sum_comm (f := fun i j : V => c j i * x f j i ω)]
        ring
  have hedge :
      (∑ e : StandardSA.Edge V, g (StandardSA.ordered e)) =
        ∑ e : StandardSA.Edge V,
          c e.1.1 e.1.2 * (x f e.1.1 e.1.2 ω + x f e.1.2 e.1.1 ω) := by
    refine sum_congr rfl fun e _ => ?_
    simp only [g,StandardSA.ordered]
    rw [← hc e.1.1 e.1.2]
    ring
  rw [hleft] at hright
  rw [← hedge]
  linarith

/-- The standard objective equals the expected directed cyclic price. -/
theorem objective_eq_directed (f : Ω → V → K) (t : ℕ) (ht : 1 ≤ t)
    (mu : (Ω → ℝ) →ₗ[ℝ] ℝ) (c : V → V → ℝ)
    (hc : ∀ u v, c u v = c v u) :
    (∑ e : StandardSA.Edge V, c e.1.1 e.1.2 *
      PathSplitLift.moments t mu (x f) {e}) =
      mu (fun ω => ∑ u : V, ∑ v : V, c u v * x f u v ω) := by
  rw [PathSplitLift.objective_moments t ht mu (x f) c]
  apply congrArg mu
  funext ω
  exact ordered_price_eq_directed f c hc ω

#print axioms feasible
#print axioms x_row_sum
#print axioms ordered_price_eq_directed
#print axioms objective_eq_directed

end

end OrderedCycle
