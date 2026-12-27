import PartDimension

/-!
# Dimension from pairs of tests

A coordinate is zero exactly when two tests agree.
Restriction to its kernel identifies the two tests. This proves
a dimension bound even when the tests are nonlinear.
-/

namespace RailBridge.PairRank
open Finset Module
noncomputable section

variable {I Y : Type} [Fintype I]

theorem test_dimension (D : Submodule (ZMod 2) (I → ZMod 2)) (P : Finset (D → Y))
    (hp : P.Nonempty) (h : ∀ i, (∃ x : D, x.val i ≠ 0) →
      ∃ a ∈ P, ∃ b ∈ P, ∀ x : D, a x = b x ↔ x.val i = 0) :
    finrank (ZMod 2) D + 1 ≤ P.card := by
  classical
  suffices hh : ∀ n, P.card ≤ n → finrank (ZMod 2) D + 1 ≤ P.card from hh _ le_rfl
  intro n hn
  induction n generalizing D with
  | zero => have := card_pos.mpr hp; omega
  | succ n ih =>
    by_cases hd : D = ⊥
    · subst D
      simpa using (show 1 ≤ P.card from card_pos.mpr hp)
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    obtain ⟨a,ha,b,hb,he⟩ := h i ⟨⟨x,hx⟩,hi⟩
    have hab : a ≠ b := fun hh => hi ((he ⟨x,hx⟩).mp (congrFun hh _))
    let L : D →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i).comp D.subtype
    let K := (LinearMap.ker L).map D.subtype
    let j : K →ₗ[ZMod 2] D := Submodule.inclusion (D.map_subtype_le _)
    let r (p : D → Y) : K → Y := p ∘ j
    have hr : r a = r b := by
      funext t
      apply (he (j t)).mpr
      obtain ⟨u,hu,hu'⟩ := t.property
      have hx : j t = u := Subtype.ext hu'.symm
      rw [hx]
      exact LinearMap.mem_ker.mp hu
    have hc : (P.image r).card < P.card := lt_of_le_of_ne card_image_le fun hh =>
      hab ((injOn_of_card_image_eq hh) ha hb hr)
    have hk : finrank (ZMod 2) K + 1 ≤ (P.image r).card := by
      apply ih K _ (hp.image r) _ (by omega)
      intro k hh
      obtain ⟨t,ht⟩ := hh
      obtain ⟨a,ha,b,hb,h⟩ := h k ⟨j t,ht⟩
      exact ⟨r a,mem_image_of_mem r ha,r b,mem_image_of_mem r hb,fun t => h (j t)⟩
    rw [show finrank (ZMod 2) K = finrank (ZMod 2) (LinearMap.ker L) from
      D.finrank_map_subtype_eq _] at hk
    have hd' := L.finrank_range_add_finrank_ker
    have ht : finrank (ZMod 2) (LinearMap.range L) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (finrank_self _)
    omega

#print axioms test_dimension

variable {L : Type} [DecidableEq L]

def tips (a b : I → L) := univ.image a ∪ univ.image b

def switches (T : Finset I) (a b : I → L) (p : L) :=
  T.filter fun i => ¬ (a i = p ↔ b i = p)

theorem switch_count {n : ℕ} (T : Finset I) (a b : I → L)
    (h : ∀ p ∈ tips a b, n ≤ (switches T a b p).card) :
    n * (tips a b).card ≤ 2 * T.card := by
  have h₂ (i) (_ : i ∈ T) :
      ((tips a b).filter fun p => ¬ (a i = p ↔ b i = p)).card ≤ 2 := by
    have hs : (tips a b).filter (fun p => ¬ (a i = p ↔ b i = p)) ⊆ {a i,b i} := by
      intro p hp
      obtain ⟨_,h'⟩ := mem_filter.mp hp
      simp only [mem_insert,mem_singleton,eq_comm (a := p)]
      tauto
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  have h₁ := sum_le_sum h
  have h₃ := sum_le_sum h₂
  simp only [switches,card_filter,sum_const,smul_eq_mul] at h₁ h₃
  rw [sum_comm] at h₃
  rw [mul_comm,mul_comm 2]
  exact h₁.trans h₃

theorem saving (D : Submodule (ZMod 2) (I → ZMod 2)) (T : Finset I)
    [DecidableEq (D → Y)] (a b : I → D → Y) (u : I)
    (hn : 2 ≤ Fintype.card I) (he : ∀ i (x : D), a i x = b i x ↔ x.val i = 0)
    (h : 1 < (tips a b).card → ∀ p ∈ tips a b, min 3 (Fintype.card I) ≤ (switches T a b p).card) :
    3 * finrank (ZMod 2) D + min 1 T.card ≤ 2 * T.card := by
  have ha (i) : a i ∈ tips a b := mem_union_left _ (mem_image_of_mem a (mem_univ _))
  have hb (i) : b i ∈ tips a b := mem_union_right _ (mem_image_of_mem b (mem_univ _))
  have hd := test_dimension D (tips a b) ⟨a u,ha u⟩ fun i _ => ⟨_,ha i,_,hb i,he i⟩
  by_cases hh : 1 < (tips a b).card
  · have hcount := switch_count T a b (h hh)
    have ht := card_le_univ T
    by_cases h₃ : 3 ≤ Fintype.card I
    · rw [min_eq_left h₃] at hcount
      omega
    rw [show min 3 (Fintype.card I) = 2 by omega] at hcount
    omega
  omega

#print axioms saving

end
end RailBridge.PairRank
