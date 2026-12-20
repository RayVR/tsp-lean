import FivePure
import GraphBoundary

/-!
# Bridge cuts on a five-port network

Each active cut with even port counts gives a site cut from one active port at each site.
Each mixed site gives two possible errors. Each marked edge gives at most one more.
-/

namespace CircuitSwitch

open Finset RailBridge
open scoped Classical

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {q : (I × Fin 5) ≃ (E × Bool)} {M : Finset E}

private theorem jump_le_add (a b c : Bool) : jump a b ≤ jump a c + jump b c := by
  revert a b c
  decide

private theorem four_mismatch_bool :
    ∀ a b c d : Bool, ones ![a, b, c, d] % 2 = 0 →
      ∀ k : Fin 4,
        let v : Fin 4 → Bool := ![a, b, c, d]
        jump (v k) a + jump (v k) b + jump (v k) c + jump (v k) d =
          if a = b ∧ a = c ∧ a = d then 0 else 2 := by
  decide

private theorem mismatch_even {x : Fin 4 → Bool} (he : Even (ones x)) (k₀ : Fin 4) :
    (∑ k : Fin 4, jump (x k₀) (x k)) = if Flat x then 0 else 2 := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext k
    fin_cases k <;> rfl
  have hmod : ones ![x 0, x 1, x 2, x 3] % 2 = 0 := by
    rw [← hx]
    exact Nat.even_iff.mp he
  have hbool := four_mismatch_bool (x 0) (x 1) (x 2) (x 3) hmod k₀
  dsimp only at hbool
  rw [← hx] at hbool
  rw [Fin.sum_univ_four]
  have heq : (if x 0 = x 1 ∧ x 0 = x 2 ∧ x 0 = x 3 then 0 else 2) =
      if Flat x then 0 else 2 := if_congr Iff.rfl rfl rfl
  exact hbool.trans heq

omit [DecidableEq I] in
/-- Each mixed site has two errors in the count of active port colors. -/
theorem Marked.active_boundary (hm : Marked q M)
    (g : E → Bool) (he : ∀ i, Even (ones (g ∘ active q i)))
    (u : I → Fin 4) :
    let f := fun i => g (active q i (u i))
    boundary (fun e => ((q.symm (e,false)).1, (q.symm (e,true)).1)) f ≤
      2 * (univ.filter fun i => ¬Flat (g ∘ active q i)).card +
        (univ.filter fun e : ↥M =>
          f (q.symm (e.val,false)).1 ≠ f (q.symm (e.val,true)).1).card := by
  intro f
  unfold boundary
  rw [← sum_add_sum_compl M (fun e : E =>
    jump (f (q.symm (e,false)).1) (f (q.symm (e,true)).1)), add_comm]
  apply Nat.add_le_add
  · calc
      ∑ e ∈ Mᶜ, jump (f (q.symm (e,false)).1) (f (q.symm (e,true)).1)
          ≤ ∑ e ∈ Mᶜ, (jump (f (q.symm (e,false)).1) (g e) +
              jump (f (q.symm (e,true)).1) (g e)) := by
            apply sum_le_sum
            intro e _
            exact jump_le_add _ _ (g e)
      _ = ∑ i, ∑ k, jump (f (q.symm (q (i, step k))).1) (g (q (i, step k)).1) := by
            exact (hm.sum_active fun z => jump (f (q.symm z).1) (g z.1)).symm
      _ = ∑ i, ∑ k, jump (f i) (g (active q i k)) := by
            apply sum_congr rfl
            intro i _
            apply sum_congr rfl
            intro k _
            simp [active]
      _ = ∑ i, if Flat (g ∘ active q i) then 0 else 2 := by
            apply sum_congr rfl
            intro i _
            exact mismatch_even (he i) (u i)
      _ = 2 * (univ.filter fun i => ¬Flat (g ∘ active q i)).card := by
            rw [mul_comm, ← smul_eq_mul, ← sum_const, sum_filter]
            apply sum_congr rfl
            intro i _
            by_cases h : Flat (g ∘ active q i) <;> simp [h]
  · rw [card_filter, Finset.sum_subtype M (fun _ => Iff.rfl)
      (fun e : E => jump (f (q.symm (e,false)).1) (f (q.symm (e,true)).1))]
    refine le_of_eq (sum_congr rfl fun e _ => ?_)
    by_cases h : f (q.symm (e.val,false)).1 = f (q.symm (e.val,true)).1 <;> simp [jump, h]

/-- An active cut with even port counts needs three or more switch or bridge links. -/
theorem Marked.bridge_cut (hm : Marked q M) (hs : Simple (fun z => (q.symm z).1))
    (h5 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      5 ≤ boundary (fun e => ((q.symm (e,false)).1,(q.symm (e,true)).1)) f)
    (g : E → Bool) (hg : ActiveCut (active q) g) (he : ∀ i, Even (ones (g ∘ active q i)))
    (u : I → Fin 4) :
    let f := fun i => g (active q i (u i))
    3 ≤ (univ.filter fun i => ¬Flat (g ∘ active q i)).card +
      (univ.filter fun e : ↥M =>
        f (q.symm (e.val,false)).1 ≠ f (q.symm (e.val,true)).1).card := by
  intro f
  by_cases hx : (univ.filter fun i => ¬Flat (g ∘ active q i)).card ≤ 2
  · have hside : ∀ b : Bool, 2 ≤ (univ.filter fun i => f i = b).card := by
      intro b
      have hpure := hm.two_pure hs g hg he hx b
      refine hpure.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2 (u i)⟩
    have hne (b : Bool) : ∃ i, f i = b := by
      obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hside b))
      exact ⟨i, (mem_filter.mp hi).2⟩
    obtain ⟨i,hi⟩ := hne false
    obtain ⟨j,hj⟩ := hne true
    have h := (h5 f ⟨i,j,by simp [hi,hj]⟩).trans (hm.active_boundary g he u)
    change 5 ≤ 2 * (univ.filter fun i => ¬Flat (g ∘ active q i)).card +
      (univ.filter fun e : ↥M =>
        f (q.symm (e.val,false)).1 ≠ f (q.symm (e.val,true)).1).card at h
    omega
  · omega

#print axioms Marked.active_boundary
#print axioms Marked.bridge_cut

end CircuitSwitch
