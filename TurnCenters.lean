import TurnPositions
import Mathlib.Data.Finset.SymmDiff

/-!
# Two prescribed distances in an even binary code

Use words of length three times the multiplier. Two centers at distance
at most twice the multiplier allow a word at exactly that distance from
each center, with two more upper bounds on its distances.
-/

namespace RailBridge.Signs

open Finset
open scoped symmDiff

variable {I : Type} [DecidableEq I] {a b c d : Finset I} {k : ℕ}

theorem xor_count (a b : Finset I) :
    (a ∆ b).card + 2 * (a ∩ b).card = a.card + b.card := by
  have hd : Disjoint (a \ b) (b \ a) := by
    rw [disjoint_left]
    exact fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [symmDiff_def,sup_eq_union,card_union_of_disjoint hd]
  have h₁ := card_sdiff_add_card_inter a b
  have h₂ := card_sdiff_add_card_inter b a
  rw [inter_comm b] at h₂
  omega

theorem xor_even (ha : a.card % 2 = 0) (hb : b.card % 2 = 0) :
    (a ∆ b).card % 2 = 0 := by
  have := xor_count a b
  omega

variable [Fintype I]

private lemma reverse_distance (hn : Fintype.card I = 3 * k) (y a c : Finset I) :
    ((y ∆ a)ᶜ ∆ c).card + (y ∆ (a ∆ c)).card = 3 * k := by
  rw [← top_symmDiff,symmDiff_assoc,symmDiff_assoc,top_symmDiff,Nat.add_comm,
    card_add_card_compl,hn]

private lemma translate (hn : Fintype.card I = 3 * k) (ha : a.card % 2 = 0)
    {y : Finset I} (hy : y.card = k) :
    (y ∆ a)ᶜ.card % 2 = 0 ∧ ((y ∆ a)ᶜ ∆ a).card = 2 * k := by
  have h := reverse_distance hn y a a
  simp only [symmDiff_self,symmDiff_bot] at h
  have := xor_count y a
  have := card_add_card_compl (y ∆ a)
  constructor <;> omega

theorem one_center (hn : Fintype.card I = 3 * k) (ha : a.card % 2 = 0)
    (hb : b.card % 2 = 0) (c d : Finset I) :
    ∃ x : Finset I, x.card % 2 = 0 ∧ (x ∆ a).card = 2 * k ∧
      (x ∆ b).card ≤ 2 * k ∧ (x ∆ c).card ≤ 2 * k ∧ (x ∆ d).card ≤ 2 * k := by
  obtain ⟨y,hy,hb',hc',hd'⟩ := three_marks (a ∆ b) (a ∆ c) (a ∆ d) hn (xor_even ha hb)
  obtain ⟨he,ha'⟩ := translate hn ha hy
  have bound (w : Finset I) (hw : 2 * (y ∩ (a ∆ w)).card ≤ (a ∆ w).card) :
      ((y ∆ a)ᶜ ∆ w).card ≤ 2 * k := by
    have := reverse_distance hn y a w
    have := xor_count y (a ∆ w)
    omega
  exact ⟨_,he,ha',bound _ hb',bound _ hc',bound _ hd'⟩

private lemma split_positions (hn : Fintype.card I = 3 * k) (he : a.card % 2 = 0)
    (hs : a.card ≤ 2 * k) (hc : c.card % 2 = 0) (hd : d.card % 2 = 0) :
    ∃ y : Finset I, y.card = k ∧ (y ∆ a).card = k ∧ k ≤ (y ∆ c).card ∧ k ≤ (y ∆ d).card := by
  by_cases hk : k = 0
  · have h : a.card = 0 := by omega
    exact ⟨∅,by simp [hk,Finset.card_eq_zero.mp h]⟩
  let j := a.card / 2
  have hj : 2 * j = a.card := by unfold j; omega
  obtain ⟨u,hu,h₁,huc,hud⟩ := two_marks (s := a) (n := j) (r := 1) c d (by decide) (by omega)
  have hv' : 2 * (k - j) + 1 ≤ aᶜ.card + 0 := by
    have := card_add_card_compl a
    omega
  obtain ⟨v,hv,h₂,hvc,hvd⟩ := two_marks (r := 0) c d (by decide) hv'
  have huv : Disjoint u v := by
    rw [disjoint_left]
    exact fun i h h' => (mem_compl.mp (hv h')) (hu h)
  have hcard : (u ∪ v).card = k := by rw [card_union_of_disjoint huv]; omega
  have ha : (u ∪ v) ∩ a = u := by
    ext i
    rw [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun hi => (mem_compl.mp (hv hi)) h.2),
      fun h => ⟨Or.inl h,hu h⟩⟩
  have bound (w : Finset I) (hw : w.card % 2 = 0)
      (huw : 2 * (u ∩ w).card ≤ (a ∩ w).card + 1)
      (hvw : 2 * (v ∩ w).card ≤ (aᶜ ∩ w).card + 0) : k ≤ ((u ∪ v) ∆ w).card := by
    have eq : (a ∩ w).card + (aᶜ ∩ w).card = w.card := by
      have h : aᶜ ∩ w = w \ a := by ext; simp; tauto
      rw [h,inter_comm,card_inter_add_card_sdiff]
    have h := xor_count (u ∪ v) w
    rw [union_inter_distrib_right] at h
    have := card_union_le (u ∩ w) (v ∩ w)
    omega
  refine ⟨_,hcard,?_,bound _ hc huc hvc,bound _ hd hud hvd⟩
  have h := xor_count (u ∪ v) a
  rw [ha] at h
  omega

theorem two_centers (hn : Fintype.card I = 3 * k) (ha : a.card % 2 = 0)
    (hb : b.card % 2 = 0) (hc : c.card % 2 = 0) (hd : d.card % 2 = 0)
    (hs : (a ∆ b).card ≤ 2 * k) :
    ∃ x : Finset I, x.card % 2 = 0 ∧ (x ∆ a).card = 2 * k ∧
      (x ∆ b).card = 2 * k ∧ (x ∆ c).card ≤ 2 * k ∧ (x ∆ d).card ≤ 2 * k := by
  obtain ⟨y,hy,hb',hc',hd'⟩ :=
    split_positions hn (xor_even ha hb) hs (xor_even ha hc) (xor_even ha hd)
  obtain ⟨he,ha'⟩ := translate hn ha hy
  have := reverse_distance hn y a b
  have := reverse_distance hn y a c
  have := reverse_distance hn y a d
  exact ⟨_,he,ha',by omega,by omega,by omega⟩

omit [Fintype I] in
private lemma next_bound {B : Finset (Finset I)} {n : ℕ} (h : B.card ≤ n + 1)
    (he : ∀ b ∈ B, b.card % 2 = 0) :
    ∃ (c : Finset I) (D : Finset (Finset I)), c.card % 2 = 0 ∧ D.card ≤ n ∧
      (∀ d ∈ D, d.card % 2 = 0) ∧ B ⊆ insert c D := by
  rcases B.eq_empty_or_nonempty with hB|⟨c,hc⟩
  · exact ⟨∅,∅,by simp [hB]⟩
  exact ⟨c,B.erase c,he c hc,by rw [card_erase_of_mem hc]; omega,
    fun d hd => he d (mem_of_mem_erase hd),by rw [insert_erase hc]⟩

private lemma single_center (hn : Fintype.card I = 3 * k) (ha : a.card % 2 = 0)
    {B : Finset (Finset I)} (h : B.card ≤ 3) (he : ∀ b ∈ B, b.card % 2 = 0) :
    ∃ x : Finset I, x.card % 2 = 0 ∧ (x ∆ a).card = 2 * k ∧
      ∀ b ∈ B, (x ∆ b).card ≤ 2 * k := by
  obtain ⟨b,C,hb,hC,heC,hs⟩ := next_bound (n := 2) h he
  obtain ⟨c,D,_,hD,heD,ht⟩ := next_bound (n := 1) hC heC
  obtain ⟨d,E,_,hE,_,hu⟩ := next_bound (n := 0) hD heD
  obtain ⟨x,hx,ha',hb',hc',hd'⟩ := one_center hn ha hb c d
  refine ⟨x,hx,ha',fun v hv => ?_⟩
  rcases mem_insert.mp (hs hv) with rfl|hvc
  · exact hb'
  rcases mem_insert.mp (ht hvc) with rfl|hvd
  · exact hc'
  rcases mem_insert.mp (hu hvd) with rfl|hve
  · exact hd'
  exact absurd (card_pos.mpr ⟨v,hve⟩) (Nat.not_lt.mpr hE)

/-- At most two distances are equalities. Up to four distances in total have bounds. -/
theorem extend_word (hn : Fintype.card I = 3 * k) {A B : Finset (Finset I)}
    (hA : A.card ≤ 2) (ht : A.card + B.card ≤ 4)
    (ha : ∀ a ∈ A, a.card % 2 = 0) (hb : ∀ b ∈ B, b.card % 2 = 0)
    (hs : ∀ a ∈ A, ∀ b ∈ A, (a ∆ b).card ≤ 2 * k) :
    ∃ x : Finset I, x.card % 2 = 0 ∧ (∀ a ∈ A, (x ∆ a).card = 2 * k) ∧
      ∀ b ∈ B, (x ∆ b).card ≤ 2 * k := by
  rcases A.eq_empty_or_nonempty with hz|h
  · obtain ⟨a,C,he,hC,heC,hsub⟩ := next_bound (n := 3) (show B.card ≤ 4 by omega) hb
    obtain ⟨x,hx,ha',hc'⟩ := single_center hn he hC heC
    refine ⟨x,hx,by simp [hz],fun v hv => ?_⟩
    rcases mem_insert.mp (hsub hv) with rfl|hvc
    · exact ha'.le
    exact hc' v hvc
  have hp := card_pos.mpr h
  by_cases h₁ : A.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h₁
    obtain ⟨x,hx,ha',hb'⟩ := single_center hn (ha a (mem_singleton_self _))
      (show B.card ≤ 3 by omega) hb
    exact ⟨x,hx,by simpa using ha',hb'⟩
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (show A.card = 2 by omega)
  have hai : a ∈ ({a,b} : Finset _) := by simp
  have hbi : b ∈ ({a,b} : Finset _) := by simp
  obtain ⟨c,D,hc,hD,heD,hsub⟩ := next_bound (n := 1) (show B.card ≤ 2 by omega) hb
  obtain ⟨d,E,hd,hE,_,hsub'⟩ := next_bound (n := 0) hD heD
  obtain ⟨x,hx,ha',hb',hc',hd'⟩ :=
    two_centers hn (ha a hai) (ha b hbi) hc hd (hs a hai b hbi)
  refine ⟨x,hx,by simp [ha',hb'],fun v hv => ?_⟩
  rcases mem_insert.mp (hsub hv) with rfl|hvd
  · exact hc'
  rcases mem_insert.mp (hsub' hvd) with rfl|hve
  · exact hd'
  exact absurd (card_pos.mpr ⟨v,hve⟩) (Nat.not_lt.mpr hE)

#print axioms extend_word

end RailBridge.Signs
