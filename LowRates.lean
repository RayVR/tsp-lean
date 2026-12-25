import LowMatching
import MatchingCuts

/-!
# Low frequencies on a matching

Use denominator 3r. Omit one or two edges. Give each other matching edge
rate two. Give the remaining edges rate 2r. Each nonroot star has at
least three edges of rate 2r.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E} {S : Finset E}

omit [Fintype V] in
private theorem matching_pair (hg : Quartic g) (v : V) (hS : (S ∩ star g v).card ≤ 1)
    {r : ℕ} {p : E → ℕ} (hp : ∀ e, p e ≤ 2*r) (ho : ∀ e ∉ S, p e = 2*r)
    (B : Finset E) (hs : B ⊆ star g v) (hb : B.card = 2) :
    PairTriangle (3*r) p B (2*r) ∧ PairTriangle (3*r) p (star g v \ B) (2*r) ∧
    (4*r ≤ (∑ e ∈ B, p e) ∨ 4*r ≤ ∑ e ∈ star g v \ B, p e) ∧
    ∀ d ∈ S ∩ star g v,
      (∑ e ∈ B, p e) + (2*r - p d) ≤ ∑ e ∈ star g v \ B, p e ∨
      (∑ e ∈ star g v \ B, p e) + (2*r - p d) ≤ ∑ e ∈ B, p e := by
  let C := star g v \ B
  have hc : C.card = 2 := by unfold C; rw [card_sdiff hs,hg.degree,hb]
  obtain ⟨d,hd,honly⟩ : ∃ d ∈ star g v, ∀ e ∈ S ∩ star g v, e = d := by
    by_cases h : (S ∩ star g v).Nonempty
    · obtain ⟨d,hd⟩ := h
      exact ⟨d,(mem_inter.mp hd).2,fun e he => card_le_one.mp hS _ he _ hd⟩
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (star g v).card by rw [hg.degree]; decide)
    exact ⟨d,hd,fun e he => (h ⟨e,he⟩).elim⟩
  have hsum (A) (ha : A ⊆ star g v) (h₂ : A.card = 2) :
      (∑ e ∈ A, p e) = if d ∈ A then p d + 2*r else 4*r := by
    obtain ⟨b,c,hbc,rfl⟩ := card_eq_two.mp h₂
    have hh (e) (he : e ∈ ({b,c} : Finset E)) (hne : d ≠ e) : p e = 2*r :=
      ho e fun h => hne (honly _ (mem_inter.mpr ⟨h,ha he⟩)).symm
    rw [sum_pair hbc]
    by_cases h : d = b
    · rw [if_pos (by simp [h]),h,hh c (by simp) (h ▸ hbc)]
    by_cases h' : d = c
    · rw [if_pos (by simp [h']),hh b (by simp) h,h',add_comm]
    rw [if_neg (by simp [h,h']),hh b (by simp) h,hh c (by simp) h']
    omega
  have := hp d
  have tri (A) (ha : A ⊆ star g v) (h₂ : A.card = 2) : PairTriangle (3*r) p A (2*r) := by
    have h : 2*r ≤ (∑ e ∈ A, p e) ∧ (∑ e ∈ A, p e) ≤ 4*r := by
      rw [hsum A ha h₂]; split <;> omega
    exact ⟨h.1,by omega,fun e _ => by have := hp e; omega⟩
  refine ⟨tri B hs hb,tri C sdiff_subset hc,?_,fun e he => ?_⟩
  · rw [hsum B hs hb,hsum C sdiff_subset hc]
    by_cases h : d ∈ B <;> simp [C,h,hd]
  rw [honly _ he,hsum B hs hb,hsum C sdiff_subset hc]
  by_cases h : d ∈ B <;> simp [C,h,hd] <;> omega

/-- The monochrome bound is 1/9 with one omission and 1/6 with two.
The cut condition improves the bounds to 1/27 and 1/24. -/
theorem matching_rows (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) {u t : V} {e f : E}
    (he : e ∈ star g u) (ht : t ≠ u) (hf : f ∈ star g t) (hef : e ≠ f) (s : Fin 4)
    {b : ℕ} (hrate : b = 2 ∨ b = 8 ∧ CircuitCuts g u 13 2)
    (hm : ∀ t, M t ⊆ star g t ∧ (M t).card = 2) :
    ∃ J : Finset V, J.card ≤ 2 ∧ ∃ D : Finset E,
      ((star g u ∩ D).card = (if s = 0 then 1 else 0) ∨
        (s ≠ 0 ∧ (star g u ∩ D).card = 2 ∧ e ∉ D)) ∧
      (star g t ∩ D).card = 1 ∧
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ a ∈ star g u ∪ star g t,
        (∑ i, if a ∈ X i then 1 else 0 : ℕ) = if a ∈ D then 0 else 2*q) ∧
      (∀ i, f ∉ X i) ∧ (∑ i, if e ∈ X i then 1 else 0 : ℕ) = 2*q ∧
      (∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0 : ℕ) = 2*q) ∧
      (∀ v, v ≠ u → ∀ B ⊆ star g v, B.card = 2 →
        (∑ i, if Odd (X i ∩ B).card then 1 else 0 : ℕ) ≤ 2*q) ∧
      ∀ v, v ≠ u → v ∉ J → ∀ a : E,
        (if (f ∈ star g u ↔ s = 0) then b+1 else b) *
          (∑ i, if ∀ d ∈ star g v, decide (d ∈ X i) = decide (a ∈ X i) then 1 else 0 : ℕ) ≤ q := by
  obtain ⟨D,S,hD,hd,he',hcard,hr,hS,h₁,h₂,hroot,J,hJ,hcov⟩ :=
    pinned_matching hg hl h6 hn he hef (hm u).1 (hm u).2 s
  have hsize : D.card ≤ 2 := by split at hcard <;> omega
  have hru : (S ∩ star g u).card ≤ 2 := (card_le_card (show S ∩ star g u ⊆ D from
    fun d h => hr d (mem_inter.mp h).2 (mem_inter.mp h).1)).trans hsize
  have hpin : star g t ∩ D = {f} := by
    ext d
    rw [mem_inter,mem_singleton]
    exact ⟨fun h => card_le_one.mp (hS t ht) _ (mem_inter.mpr ⟨hD h.2,h.1⟩) _
      (mem_inter.mpr ⟨hD hd,hf⟩),fun h => h.symm ▸ And.intro hf hd⟩
  let r := if (f ∈ star g u ↔ s = 0) then b+1 else b
  have hb : b = 2 ∨ b = 8 := hrate.imp_right And.left
  have hrp : 2 ≤ r := by unfold r; split <;> omega
  have heq : r + D.card = b + 2 := by rw [hcard]; unfold r; split <;> omega
  let p (a : E) := if a ∈ D then 0 else if a ∈ S then 2 else 2*r
  have hp (a) : p a ≤ 2*r := by unfold p; split_ifs <;> omega
  have ho (a) (ha : a ∉ S) : p a = 2*r := by simp [p,ha,mt (@hD a) ha]
  have H (v) (hv : v ≠ u) := matching_pair hg v (hS v hv) hp ho
  have hmark (v) (hv : v ≠ u) := H v hv (M v) (hm v).1 (hm v).2
  have htri (B) (hs : B ⊆ star g u) (hb : B.card = 2) (hbd : ¬ B ⊆ D) :
      PairTriangle (3*r) p B (2*r) := by
    obtain ⟨a,ha,ha'⟩ := not_subset.mp hbd
    have hlow : 2*r ≤ ∑ i ∈ B, p i :=
      (ho a (fun h => ha' (hr a (hs ha) h))).symm.trans_le
        (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) ha)
    have hhigh := sum_le_sum (s := B) fun i _ => hp i
    rw [sum_const,smul_eq_mul,hb] at hhigh
    exact ⟨hlow,by omega,fun d _ => by have := hp d; omega⟩
  have hx := spread_rates hg hl h6 hn hm (r := r) (l := 2) (D := D) (by omega)
    hrp hp (by
      intro f F B c hbig hhigh
      rcases hrate with h|⟨h,hcuts⟩
      · omega
      have hwide : 12 ≤ ∑ a ∈ B, c a := by
        apply matching_split_width hcuts hg hl h6 hn hS hru hm f hbig
        refine (card_le_card ?_).trans hhigh
        intro a ha
        obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
        apply mem_filter.mpr
        refine ⟨ha,?_⟩
        cases a with
        | inl e => exact ho e (by simpa using hn)
        | inr => rfl
      omega) (by
      intro e he
      simp only [p,if_neg he]
      split <;> omega) (by
      intro v
      by_cases hv : v = u
      · subst v
        exact ⟨htri _ (hm u).1 (hm u).2 h₁,htri _ sdiff_subset
          (by rw [card_sdiff (hm u).1,hg.degree,(hm u).2]) h₂⟩
      exact ⟨(hmark v hv).1,(hmark v hv).2.1⟩)
  obtain ⟨k,hk,hk'⟩ := hx
  rw [mul_assoc 3 r k] at hk'
  obtain ⟨X,hX,hfreq,hodd⟩ := hk'
  have hodd' (v) : (∑ i, if Odd (X i ∩ M v).card then 1 else 0 : ℕ) = 2*(r*k) :=
    (hodd v).trans (by ring)
  refine ⟨J,hJ,D,hroot.imp_right (fun h => ⟨h.1,h.2,he'⟩),by rw [hpin,card_singleton],
    r*k,Nat.mul_pos (by omega) hk,X,hX,fun a ha => ?_,fun i => ?_,?_,hodd',
    fun v hv B hs hb => ?_,fun v hv hj a => ?_⟩
  · rw [hfreq]
    by_cases h : a ∈ D
    · simp [p,h]
    have hn : a ∉ S := by
      intro hh
      apply h
      rcases mem_union.mp ha with h|h
      · exact hr _ h hh
      have heq := card_le_one.mp (hS t ht) _ (mem_inter.mpr ⟨hh,h⟩) _
        (mem_inter.mpr ⟨hD hd,hf⟩)
      exact heq.symm ▸ hd
    rw [if_neg h,ho a hn]
    ring
  · have h := hfreq f
    rw [show p f = 0 from if_pos hd,mul_zero,sum_eq_zero_iff] at h
    simpa using h i (mem_univ i)
  · rw [hfreq,ho _ (fun h => he' (hr _ he h))]
    ring
  · have pair (A) (hA : A.card = 2) (ht : 4*r ≤ ∑ e ∈ A, p e) :
        (∑ i, if Odd (X i ∩ A).card then 1 else 0 : ℕ) ≤ 2*(r*k) := by
      refine pair_rate_bound hfreq A hA (.inr ?_)
      exact (show 4*(r*k) = k * (4*r) by ring).trans_le (Nat.mul_le_mul_left k ht)
    rcases (H v hv B hs hb).2.2.1 with h|h
    · exact pair B hb h
    simpa only [fun i => odd_other_pair hs (hX i)] using
      pair (star g v \ B) (by rw [card_sdiff hs,hg.degree,hb]) h
  obtain ⟨d,hd'⟩ := hcov _ hv hj
  have h := spread_mono hg hX hfreq (hm v).1 (hm v).2 (hodd' v)
    ((hmark v hv).2.2.2 d hd') a
  apply Nat.mul_le_mul_left r
  have hp' : p d ≤ 2 := by unfold p; rw [if_pos (mem_inter.mp hd').1]; split <;> decide
  rw [Nat.mul_sub,mul_left_comm k,mul_comm k r] at h
  have := Nat.mul_le_mul_left k hp'
  rw [mul_comm k 2] at this
  omega

#print axioms matching_rows
end
end RailBridge.Paired
