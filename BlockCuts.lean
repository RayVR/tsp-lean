import PetersenBlocks

/-!
# Six edges on each proper cut

A cut through the three terminals of a block uses two or more edges.
If only one terminal changes sides, each block with an internal change adds two or more edges.
If all terminals agree, two internal changes cost six or more.
-/
namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired

noncomputable section

private def outside (z : Point → Bool) := ∑ j, (z (.inl j)).toNat

private def inside (z : Point → Bool) := ∑ i, (z (.inr i)).toNat

private def turns (z : Point → Bool) :=
  ∑ j : Fin 3, jump (z (.inl j)) (z (.inl (j+1)))

private def localBounds (z : Point → Bool) : Prop :=
  turns z ≤ boundary piece z ∧
  (outside z ≤ 1 → 2 * outside z + 2 * min 1 (inside z) ≤ boundary piece z) ∧
  (outside z = 0 → min 6 (4 * inside z) ≤ boundary piece z)

set_option maxHeartbeats 3200000 in
private theorem piece_cut (z : Point → Bool) : localBounds z := by
  have h : ∀ a b c d e f g k l m n : Bool, localBounds
      (Sum.elim ![a,b,c] ![d,e,f,g,k,l,m,n]) := by
    unfold localBounds
    decide +kernel
  have he : z = Sum.elim ![z (.inl 0),z (.inl 1),z (.inl 2)]
      ![z (.inr 0),z (.inr 1),z (.inr 2),z (.inr 3),
        z (.inr 4),z (.inr 5),z (.inr 6),z (.inr 7)] := by
    funext a
    rcases a with j|i
    · fin_cases j <;> rfl
    fin_cases i <;> rfl
  rw [he]
  apply h

private theorem block_sum (z : Site → Bool) :
    boundary graph z = ∑ v, boundary piece (z ∘ attach v) := by
  rw [boundary,Fintype.sum_prod_type]
  rfl

private theorem boundary_terminal (z : Site → Bool) :
    boundary (fun p : Port => (p.1,(rotor p).1)) (z ∘ Sum.inl) ≤ boundary graph z := by
  rw [block_sum,boundary,← Equiv.sum_comp incidence,Fintype.sum_prod_type]
  refine sum_le_sum fun v _ => ?_
  simp only [rotate,Function.comp_apply]
  exact (piece_cut (z ∘ attach v)).1

private theorem count_terminal (z : Site → Bool) :
    (∑ v, outside (z ∘ attach v)) = 2 * ∑ e : Edge, (z (.inl e)).toNat := by
  have h := Equiv.sum_comp incidence (fun p => (z (.inl p.1)).toNat)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool,← two_mul,← mul_sum] at h
  exact h

private theorem outer_inj (v : City) : Function.Injective (fun j : Fin 3 => (incidence (v,j)).1) :=
  fun _ _ h => Sum.inl.inj (attach_inj v (congrArg Sum.inl h))

private theorem few (z : Site → Bool) (ht : (∑ e : Edge, (z (.inl e)).toNat) ≤ 1)
    (hz : boundary graph z < 6) : (∑ a, (z a).toNat) ≤ 1 := by
  have hb (v : City) : outside (z ∘ attach v) ≤ ∑ e : Edge, (z (.inl e)).toNat := by
    have h := sum_le_univ_sum_of_nonneg
      (s := univ.image (fun j : Fin 3 => (incidence (v,j)).1))
      (f := fun e => (z (.inl e)).toNat) (fun _ => Nat.zero_le _)
    rw [sum_image (outer_inj v).injOn] at h
    exact h
  rw [block_sum] at hz
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ e : Edge, (z (.inl e)).toNat) + (∑ v, inside (z ∘ attach v)) ≤ 1
  rcases ht.eq_or_lt with ht|ht
  · have h := sum_le_sum (s := univ)
      (fun v _ => (piece_cut (z ∘ attach v)).2.1 ((hb v).trans ht.le))
    rw [sum_add_distrib,← mul_sum,← mul_sum,count_terminal,ht] at h
    have hf : ∀ v, inside (z ∘ attach v) = 0 := by
      intro v
      have hh : min 1 (inside (z ∘ attach v)) ≤ ∑ w, min 1 (inside (z ∘ attach w)) :=
        single_le_sum (f := fun w => min 1 (inside (z ∘ attach w))) (fun _ _ => Nat.zero_le _)
          (mem_univ v)
      omega
    simp [hf,ht]
  · have ha (v) : 4 * inside (z ∘ attach v) ≤ boundary piece (z ∘ attach v) := by
      have hf := (piece_cut (z ∘ attach v)).2.2 (by have := hb v; omega)
      have hj : boundary piece (z ∘ attach v) ≤ ∑ w, boundary piece (z ∘ attach w) :=
        single_le_sum (f := fun w => boundary piece (z ∘ attach w)) (fun _ _ => Nat.zero_le _)
          (mem_univ v)
      omega
    have h := sum_le_sum (s := univ) (fun v _ => ha v)
    rw [← mul_sum] at h
    omega

private theorem count_true {V : Type} [Fintype V] (f : V → Bool) :
    (∑ v, (f v).toNat) = (univ.filter fun v => f v = true).card := by
  rw [card_filter]
  exact sum_congr rfl fun v _ => by cases f v <;> rfl

private theorem few_or_few (z : Site → Bool) (hz : boundary graph z < 6) :
    (∑ a, (z a).toNat) ≤ 1 ∨ (∑ a, (!z a).toNat) ≤ 1 := by
  let S := univ.filter fun e : Edge => z (.inl e) = true
  have hc : Sᶜ = univ.filter fun e : Edge => (!z (.inl e)) = true := by
    ext e
    simp [S]
  by_cases h : 2 ≤ S.card
  · right
    apply few
    · rw [count_true,← hc]
      by_contra! ht
      have hr := rotor_six S h ht
      have he : (fun e => decide (e ∈ S)) = z ∘ Sum.inl := by ext; simp [S]
      rw [he] at hr
      exact (not_lt.mpr (hr.trans (boundary_terminal z))) hz
    · simpa [boundary,jump] using hz
  · left
    apply few _ _ hz
    rw [count_true]
    exact Nat.le_of_lt_succ (lt_of_not_ge h)

theorem six : SixCuts graph := by
  intro T ht hc
  by_contra! h
  obtain h' | h' := few_or_few _ h
  · rw [count_true] at h'
    simp at h'
    omega
  rw [count_true] at h'
  have he : (univ.filter fun a => (!decide (a ∈ T)) = true) = Tᶜ := by ext; simp
  rw [he] at h'
  omega

private theorem small (z : Site → Bool) (hn : PathSubtour.Nonconstant z)
    (hs : (∑ a, (z a).toNat) ≤ 1) : 4 ≤ boundary graph z := by
  obtain ⟨u,v,h⟩ := hn
  rw [count_true] at hs
  have ht : (univ.filter fun a => z a = true).Nonempty := by
    cases hu : z u
    · exact ⟨v,mem_filter.mpr ⟨mem_univ _,by cases hv : z v <;> simp_all⟩⟩
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨w,hw⟩ := card_eq_one.mp (hs.antisymm (card_pos.mpr ht))
  have hz : z = fun a => decide (a = w) := by
    ext a
    have hf : z a = true ↔ a = w := by simpa using Finset.ext_iff.mp hw a
    cases ha : z a <;> simp [← hf,ha]
  rw [hz,← degree w,Paired.star,card_filter,boundary]
  simp [jump,ite_not]

theorem quartic : Quartic graph := by
  refine ⟨degree,?_⟩
  intro z hn
  by_contra! h
  rcases few_or_few z (by omega) with hs|hs
  · exact not_lt.mpr (small z hn hs) h
  have hn' : PathSubtour.Nonconstant (fun a => !z a) := by
    obtain ⟨u,v,hv⟩ := hn
    exact ⟨u,v,by simpa using hv⟩
  exact not_lt.mpr (show 4 ≤ boundary graph z by simpa [boundary,jump] using small _ hn' hs) h

#print axioms six
#print axioms quartic

end
end Petersen.Blocks
