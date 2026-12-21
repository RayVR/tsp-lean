import ParallelLoads
import TripleParityJoin

/-!
# Two paths at a split

A single odd contact uses the path to that contact.
The other rows have two slots each. One slot supplies a connected path.
The other gives the edges for a parity correction.
-/

namespace TightChain
open Finset RailBridge RailBridge.Subdivision

/-- The two path budgets suffice for all rows. Preserve each odd incidence. -/
private theorem path_slots {q : ℕ} (n : Fin (3*q) → Bool → ℕ)
    (hc : ∀ b, (∑ j, n j b) ≤ 2*q)
    (ho : 2*q ≤ (univ.filter fun j => Odd (n j false + n j true)).card) :
    ∃ a : Fin (3*q) → Bool → ℕ, (∀ b, (∑ j, a j b) ≤ 2*q) ∧
      (∀ j b, n j b % 2 ≤ a j b) ∧
      (∀ j, a j false + a j true =
        if Odd (n j false + n j true) then 1 else 2) ∧
      (univ.filter fun j => a j false + a j true = 2).card ≤ q := by
  let old (j : Fin (3*q)) (b : Bool) := n j b % 2
  let d (j : Fin (3*q)) := if old j false + old j true = 0 then 2 else 0
  let c (b : Bool) := 2*q - ∑ j, old j b
  have hs (b) : ∑ j, old j b ≤ 2*q :=
    (sum_le_sum (fun j _ => Nat.mod_le (n j b) 2)).trans (hc b)
  have ht (j) : old j false + old j true + d j +
      (if Odd (n j false + n j true) then 1 else 0) = 2 := by
    simp only [d,old,Nat.odd_iff]
    split_ifs <;> omega
  have hb : (∑ j, old j false) + (∑ j, old j true) + (∑ j, d j) ≤ 4*q := by
    have h := congrArg (fun f : Fin (3*q) → ℕ => ∑ j, f j) (funext ht)
    dsimp only at h
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← card_filter,sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul] at h
    omega
  have hh : (∑ j, d j) ≤ ∑ b, c b := by
    rw [Fintype.sum_bool]
    dsimp [c]
    omega
  obtain ⟨t,hd,hcap⟩ := slots d c hh
  let a (j : Fin (3*q)) (b : Bool) := old j b + t j b
  have ha (j) : a j false + a j true = if Odd (n j false + n j true) then 1 else 2 := by
    have h := hd j
    rw [Fintype.sum_bool] at h
    have h' := ht j
    dsimp only [a]
    split_ifs at h' ⊢ <;> omega
  refine ⟨a,fun b => ?_,fun j b => Nat.le_add_right _ _,ha,?_⟩
  · have h := hcap b
    dsimp [c] at h
    simp only [a,sum_add_distrib]
    have := hs b
    omega
  · let S := univ.filter fun j => Odd (n j false + n j true)
    have h : (univ.filter fun j => a j false + a j true = 2) = Sᶜ := by
      ext j
      simp only [mem_filter,mem_univ,true_and,ha,mem_compl,S]
      split <;> simp [*]
    rw [h,card_compl,Fintype.card_fin]
    change 2*q ≤ S.card at ho
    omega

variable {W E : Type} [Fintype W] [Fintype E]
  {P : Bool → E → W × W} {t : Bool → W} {o : W}

omit [Fintype W] in
private theorem unit_term (B : Bool) (a : E → Bool) (f : Bool → E → ZMod 2) :
    (∑ b, ∑ e, ((if b = B ∧ a e then 1 else 0 : ℕ) : ZMod 2) * f b e) =
      ∑ e ∈ univ.filter (fun e => a e), f B e := by
  rw [sum_eq_single_of_mem B (mem_univ _)]
  · simp [sum_filter]
  intro b _ hb
  simp [hb]

private theorem double_slot (hp : ∀ b, ∀ h : W → Bool, (∀ e, h (P b e).1 = h (P b e).2) →
      ∀ u v, h u = h v)
    (a : Bool → ℕ) (ha : a false + a true = 2) :
    ∃ y : Bool → E → ℕ, (∀ b e, y b e ≤ a b) ∧
      (∀ h : W → Bool, (∀ b e, 0 < y b e → h (P b e).1 = h (P b e).2) →
        ∀ u v, h u = h v) ∧
      ∀ z : W → ZMod 2,
        (∑ b, ∑ e, (y b e : ZMod 2) * (z (P b e).1 + z (P b e).2)) = 0 := by
  classical
  obtain ⟨u,v,huv⟩ : ∃ u v : Bool, ∀ b : Bool,
      (if b = u then 1 else 0) + (if b = v then 1 else 0) = a b := by
    rcases (show a false = 0 ∨ a false = 1 ∨ a false = 2 by omega) with h|h|h
    · exact ⟨true,true,fun b => by cases b <;> simp <;> omega⟩
    · exact ⟨false,true,fun b => by cases b <;> simp <;> omega⟩
    exact ⟨false,false,fun b => by cases b <;> simp <;> omega⟩
  let L (z : W → ZMod 2) := ∑ e, (z (P u e).1 + z (P u e).2)
  obtain ⟨R,hR⟩ := subset_parity_exists (P v) (hp v) L (by
    intro f g
    simp only [L,Pi.add_apply,sum_add_distrib]
    abel) (by simp [L,CharTwo.add_self_eq_zero])
  let y (b : Bool) (e : E) := (if b = u then 1 else 0) +
    (if b = v ∧ e ∈ R then 1 else 0 : ℕ)
  refine ⟨y,fun b e => ?_,fun h hh => hp u h (fun e => hh u e (by simp [y])),?_⟩
  · rw [← huv b]
    by_cases h : e ∈ R <;> simp [y,h]
  intro z
  let f (b : Bool) (e : E) := z (P b e).1 + z (P b e).2
  have h₁ := unit_term u (fun _ : E => true) f
  have h₂ := unit_term v (fun e => decide (e ∈ R)) f
  simp only [and_true,filter_true_of_mem (fun _ _ => rfl)] at h₁
  simp only [decide_eq_true_eq,filter_mem_eq_inter,univ_inter] at h₂
  simp only [y,Nat.cast_add,add_mul,sum_add_distrib]
  rw [h₁,h₂,show (univ.filter fun _ : E => True) = univ by simp]
  change L z + (∑ e ∈ R, (z (P v e).1 + z (P v e).2)) = 0
  rw [hR,CharTwo.add_self_eq_zero]

private theorem slot_row (hp : ∀ b, ∀ h : W → Bool, (∀ e, h (P b e).1 = h (P b e).2) →
      ∀ u v, h u = h v)
    (he : ∀ b, ∀ z : W → ZMod 2, (∑ e, (z (P b e).1 + z (P b e).2)) = z o + z (t b))
    {n a : Bool → ℕ} (ha : ∀ b, n b % 2 ≤ a b)
    (hc : a false + a true = if Odd (n false + n true) then 1 else 2) :
    ∃ y : Bool → E → ℕ, (∀ b e, y b e ≤ a b) ∧
      (∀ h : W → Bool, (∀ b e, 0 < y b e → h (P b e).1 = h (P b e).2) →
        ∀ u v, h u = h v) ∧
      ∀ z : W → ZMod 2,
        (∑ b, ∑ e, (y b e : ZMod 2) * (z (P b e).1 + z (P b e).2)) =
          ∑ b, (n b : ZMod 2) * (z o + z (t b)) := by
  have hm (b) : ((n b % 2 : ℕ) : ZMod 2) = n b := by simp
  by_cases h : ∃ b, 0 < n b % 2
  · obtain ⟨b,hb⟩ := h
    refine ⟨fun a _ => n a % 2,fun i _ => ha i,fun z hz => hp b z (fun e => hz b e hb),?_⟩
    intro z
    exact sum_congr rfl fun i _ => by simp only [hm,← mul_sum,he]
  push_neg at h
  have hh (b) : (n b : ZMod 2) = 0 := by
    rw [← hm, Nat.eq_zero_of_le_zero (h b)]
    simp
  have h2 : a false + a true = 2 := by
    rw [hc,if_neg]
    rw [Nat.odd_iff]
    have := h true
    have := h false
    omega
  obtain ⟨y,hy,hp',he'⟩ := double_slot hp a h2
  exact ⟨y,hy,hp',fun z => by simp only [he',hh,zero_mul,sum_const_zero]⟩

/-- The same list satisfies the two edge budgets and the endpoint parity of each row. -/
theorem assign_paths {q : ℕ} (hp : ∀ b, ∀ h : W → Bool,
      (∀ e, h (P b e).1 = h (P b e).2) → ∀ u v, h u = h v)
    (he : ∀ b, ∀ z : W → ZMod 2, (∑ e, (z (P b e).1 + z (P b e).2)) = z o + z (t b))
    (n : Fin (3*q) → Bool → ℕ)
    (hc : ∀ b, (∑ j, n j b) ≤ 2*q)
    (ho : 2*q ≤ (univ.filter fun j => Odd (n j false + n j true)).card) :
    ∃ y : Fin (3*q) → Bool → E → ℕ,
      (∀ b e, (∑ j, y j b e) ≤ 2*q) ∧
      (∀ j, ∀ h : W → Bool, (∀ b e, 0 < y j b e → h (P b e).1 = h (P b e).2) →
        ∀ u v, h u = h v) ∧
      (∀ j, ∀ z : W → ZMod 2,
        (∑ b, ∑ e, (y j b e : ZMod 2) * (z (P b e).1 + z (P b e).2)) =
          ∑ b, (n j b : ZMod 2) * (z o + z (t b))) ∧
      (univ.filter fun j => ∃ e f, 2 ≤ y j false e + y j true f).card ≤ q := by
  classical
  obtain ⟨a,hb,ha,hs,ht⟩ := path_slots n hc ho
  choose y hy hp' he' using fun j => slot_row hp he (ha j) (hs j)
  refine ⟨y,fun b e => (sum_le_sum fun j _ => hy j b e).trans (hb b),hp',he',?_⟩
  refine le_trans (card_le_card ?_) ht
  intro j hj
  rw [mem_filter] at hj ⊢
  obtain ⟨e,f,hef⟩ := hj.2
  have hl' := hef.trans (Nat.add_le_add (hy j false e) (hy j true f))
  have := hs j
  exact ⟨hj.1, by split_ifs at this <;> omega⟩

#print axioms assign_paths
end TightChain
