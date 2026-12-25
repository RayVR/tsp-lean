import TurnForests
import TurnPaths
import RankSwap

/-!
# The two initial colors must supply the edges of a repair increase

Use arbitrary allowances for the edges. At one price level each initial
color gives a forest larger than the total allowance at that level.
An order of adjacent turns also locates cuts on the edges of the order.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Nonempty W] {g : E → V × V} {G : E → W × W}
    {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ} {x y : E → Bool}
    {δ : ℝ} {c : (E → Bool) → ℝ}

/-- The allowances can depend on the edge. Select the level before the
initial spanning sets. For each new color there are two disjoint forests
of equal size, one in each initial color. Each forest has a cut for
each edge. The cut also meets the other forest of that new color. -/
theorem LevelCharge.turn_forests (h : LevelCharge g G u r s w c δ)
    (hall : Connected G univ) (hx : Parity g x) (hy : Parity g y)
    (hs : cutState (y ∘ r) = cutState (x ∘ r))
    {a : E → ℝ} (ha : c y + 6 * (∑ e, w e * a e) < c x) :
    ∃ (l : ℝ) (P : Finset E), 0 ≤ l ∧ (∀ e, e ∈ P ↔ l < w e) ∧ P.Nonempty ∧
      ∃ n : Bool → ℕ, (∑ e ∈ P, a e) < ∑ k, (n k : ℝ) ∧
        ∀ (F : Bool → Finset E), (∀ b, Spans G ((F b ∩ color x b) ∪ Pᶜ) (color x b)) →
        ∀ k, ∃ B : Bool → Finset E,
          (∀ b, (B b).card = n k ∧ B b ⊆ F b ∩ P ∩ color x b ∩ color y k) ∧
          ∀ b, ∀ e ∈ B b, ∃ v : W → Bool, v (G e).1 ≠ v (G e).2 ∧
            (∀ j, v (G j).1 ≠ v (G j).2 → j ∈ P ∧ y j = k ∧ (j ∈ B b → j = e)) ∧
            ∃ j ∈ B (!b), v (G j).1 ≠ v (G j).2 := by
  classical
  obtain ⟨f,hf,hr⟩ := h.change x y hx hy hs
  obtain ⟨l,hl,hpos⟩ : ∃ l : ℝ, 0 ≤ l ∧
      0 < ∑ e ∈ univ.filter (fun e => l < w e), (f e - a e) := by
    by_contra! hn
    have hh := (level_sums h.floor.nonneg (fun e => f e - a e) hn).1
    simp only [mul_sub,sum_sub_distrib] at hh
    linarith only [hh,hf,ha]
  let P := univ.filter fun e => l < w e
  have hp (e) : e ∈ P ↔ l < w e := by simp [P]
  change 0 < ∑ e ∈ P, (f e - a e) at hpos
  have hn : P.Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at hpos
  obtain ⟨A,hc,hz,he⟩ := turn_cut_tests hall P univ (fun _ => Classical.arbitrary W)
  have hcount := he x y (fun _ => false) (by simp)
  let R (k : Bool) := (A x y).filter fun i => (!i.1) = k
  refine ⟨l,P,hl,hp,hn,fun k => (R k).card,?_,fun F hF k => ?_⟩
  · have hsize : (∑ k, (R k).card) = (A x y).card := by
      simpa [R] using sum_card_fiberwise_eq_card_filter (A x y) univ (fun i => !i.1)
    rw [← Nat.cast_sum,hsize]
    rw [sum_sub_distrib,hr l hl P hp,← Nat.cast_sum,← Nat.cast_sum] at hpos
    have h' : ((∑ b, repairRank G (color y b) P) : ℝ) ≤
        (∑ b, repairRank G (color x b) P) + ((A x y).card : ℝ) := by
      exact_mod_cast (by omega : (∑ b, repairRank G (color y b) P) ≤
        (∑ b, repairRank G (color x b) P) + (A x y).card)
    simp only [Nat.cast_sum] at h' hpos
    linarith only [h',hpos]
  have hc' (i) (hi : i ∈ R k) :
      i.2 ∈ (Uniform.clusters G (color y i.1 ∪ Pᶜ) univ).parts ∧ i.1 ≠ k := by
    obtain ⟨hm,hk⟩ := mem_filter.mp hi
    exact ⟨(hc x y i hm).1,by rw [← hk]; cases i.1 <;> decide⟩
  obtain ⟨B,hb,hcut,_⟩ := turn_cut_trees k hc' (x := x) (fun p => by
    obtain ⟨z,_,ht,hs'⟩ := hz x y p
    exact ⟨z,ht,fun i hi => hs' i (mem_filter.mp hi).1⟩) F hF
  exact ⟨B,hb,hcut⟩

#print axioms LevelCharge.turn_forests


omit [DecidableEq W] [Nonempty W] [Fintype W] [DecidableEq E] in
private theorem path_cut (w : E → ℝ) {T : Finset W} {v : W} {k : W → ℕ}
    {b : Bool} {s : ℝ} (hs : 0 < s)
    (h : ∀ l, 0 ≤ l → l < s → ¬ ∃ u ∈ T, k u < k v ∧
      ∀ f : W → Bool, (∀ e, w e ≤ l ∨ y e = b → f (G e).1 = f (G e).2) → f v = f u) :
    ∃ p : W → Bool, p v = true ∧ (∀ u ∈ T, k u < k v → p u = false) ∧
      ∀ e, p (G e).1 ≠ p (G e).2 → s ≤ w e ∧ y e ≠ b := by
  classical
  obtain ⟨l,hl,hm⟩ := exists_max_image
    (insert 0 ((univ.image w).filter fun a => a < s)) id ⟨0,mem_insert_self ..⟩
  have h₀ : 0 ≤ l := hm 0 (mem_insert_self ..)
  have hlt : l < s := (mem_insert.mp hl).elim (fun e => e.symm ▸ hs) fun h => (mem_filter.mp h).2
  let R (u) := ∀ f : W → Bool,
    (∀ e, w e ≤ l ∨ y e = b → f (G e).1 = f (G e).2) → f v = f u
  let p (u) := decide (R u)
  refine ⟨p,by simp [p,R],fun u hu hlt' => ?_,fun e he => ?_⟩
  · have hn : ¬ R u := fun hr => h l h₀ hlt ⟨u,hu,hlt',hr⟩
    simp [p,hn]
  have hn (hi : w e ≤ l ∨ y e = b) : False := by
    have hh : R (G e).1 ↔ R (G e).2 :=
      ⟨fun a f hf => (a f hf).trans (hf e hi),fun a f hf => (a f hf).trans (hf e hi).symm⟩
    exact he (by simp [p,hh])
  exact ⟨le_of_not_gt fun hle => hn (.inl (hm (w e) (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_image_of_mem w (mem_univ _),hle⟩)))),fun h => hn (.inr h)⟩

/-- Give each turn after the first an edge to an earlier turn. An increase
in price needs cuts at some of these edges. Each cut has one new color
and the two initial colors. Add the price increases across turns. -/
theorem LevelCharge.turn_losses (h : LevelCharge g G u r s w c δ)
    (hall : Connected G univ) (hx : Parity g x) (hy : Parity g y)
    (hs : cutState (y ∘ r) = cutState (x ∘ r))
    (T : Finset W) {σ : W → Bool}
    (ht : ∀ v ∉ T, ∀ i ∈ star G v, y i = (x i != σ v))
    {k : W → ℕ} (hk : Function.Injective k) (t : W → E)
    (he : ∀ v ∈ T, (∃ j ∈ T, k j < k v) → ∃ j ∈ T, k j < k v ∧
      (G (t v) = (v,j) ∨ G (t v) = (j,v))) :
    ∃ d : W → ℝ, (∀ v, 0 ≤ d v) ∧ c x - c y ≤ 6 * ∑ v, d v ∧
      ∀ v, 0 < d v → v ∈ T ∧ ∃ j ∈ T, k j < k v ∧ ∃ l : ℝ, 0 ≤ l ∧
        (∀ f : W → Bool, (∀ i, w i ≤ l ∨ x i ≠ x (t v) → f (G i).1 = f (G i).2) → f v = f j) ∧
        ∃ p : W → Bool, p v = true ∧ (∀ a ∈ T, k a < k v → p a = false) ∧
          p (G (t v)).1 ≠ p (G (t v)).2 ∧
          (∀ i, p (G i).1 ≠ p (G i).2 → l + d v ≤ w i ∧ y i = y (t v)) ∧
          ∃ i, p (G i).1 ≠ p (G i).2 ∧ x i ≠ x (t v) := by
  classical
  obtain ⟨a,hn,hp,hchange⟩ := turn_path_prices hall h.floor.nonneg T
    (k := fun _ _ => k) (fun _ _ => hk)
  obtain ⟨f,hf,hr⟩ := h.change x y hx hy hs
  rw [hchange x y σ ht f hr] at hf
  let q (z : E → Bool) (v) := a z (!z (t v)) v
  have hsum (z) : (∑ b, ∑ v, a z b v) = ∑ v, q z v := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    have hz : a z (z (t v)) v = 0 := by
      refine le_antisymm ((hp z _ v 0 le_rfl).mpr (fun hv ha => ?_)) (hn z _ _)
      obtain ⟨j,hj,hlt,hij⟩ := he v hv ha
      refine ⟨j,hj,hlt,fun p h₀ => ?_⟩
      have hh := h₀ (t v) (.inr rfl)
      rcases hij with h|h
      · simpa [h] using hh
      simpa [h] using hh.symm
    rw [Fintype.sum_bool]
    unfold q
    cases hbit : z (t v) <;> simp [hbit] at hz ⊢ <;> simp [hz]
  rw [hsum,hsum,← sum_sub_distrib] at hf
  let d (v) := max 0 (q y v - q x v)
  refine ⟨d,fun _ => le_max_left _ _,hf.le.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => le_max_right _ _) (by norm_num)),fun v hv => ?_⟩
  have hlt : q x v < q y v := sub_pos.mp ((lt_max_iff.mp hv).resolve_left (lt_irrefl _))
  have h₀ : 0 ≤ q x v := hn ..
  have hpos := h₀.trans_lt hlt
  have hfail (l) (hl : 0 ≤ l) (hle : l < q y v) :=
    mt (hp y (!y (t v)) v l hl).mpr (not_le_of_gt hle)
  have hvT : v ∈ T := by_contra fun h => hfail 0 le_rfl hpos fun h' => (h h').elim
  have hprev : ∃ j ∈ T, k j < k v := by_contra fun h =>
    hfail 0 le_rfl hpos fun _ h' => (h h').elim
  obtain ⟨j,hj,hj',hpath⟩ := (hp x (!x (t v)) v _ h₀).mp le_rfl hvT hprev
  have hpath' : ∀ f : W → Bool,
      (∀ i, w i ≤ q x v ∨ x i ≠ x (t v) → f (G i).1 = f (G i).2) → f v = f j := by
    intro p hcon
    exact hpath p fun i hi => hcon i (hi.imp_right (fun heq => by simp [heq]))
  obtain ⟨p,pv,pj,pc⟩ := path_cut (G := G) (y := y) (k := k) (T := T)
    (v := v) (b := !y (t v)) w hpos (fun l hl hle h' =>
      hfail l hl hle (fun _ _ => h'))
  have hcut (i) (hi : p (G i).1 ≠ p (G i).2) : q x v + d v ≤ w i ∧ y i = y (t v) := by
    have h' := pc i hi
    unfold d
    rw [max_eq_right (sub_nonneg.mpr hlt.le),add_sub_cancel]
    exact ⟨h'.1,(show ∀ a b : Bool, a ≠ !b → a = b by decide) _ _ h'.2⟩
  refine ⟨hvT,j,hj,hj',q x v,h₀,hpath',p,pv,pj,?_,hcut,?_⟩
  · obtain ⟨j,hj,hk',h₁|h₁⟩ := he v hvT hprev <;> simp [h₁,pv,pj j hj hk']
  by_contra! hnone
  have eq := hpath' p (fun i hi => by
    by_contra hc
    rcases hi with hle|hne
    · exact (not_lt_of_ge hle) ((lt_add_of_pos_right _ hv).trans_le (hcut i hc).1)
    exact hne (hnone i hc))
  simp [pv,pj j hj hj'] at eq

#print axioms LevelCharge.turn_losses
end
end RailBridge.Paired
