import Graft.Weights

/-!
# Three walks on the blocks of two orders

Add the two lists, with one primary row on each side.
Each side gives its two crossing contacts to the last row.
-/

namespace Graft.Layout
open Finset Spine RailBridge
open scoped Classical
noncomputable section

variable {I E : Type} [LinearOrder I] [DecidableEq E] {D : Layout I E}
    {X F J : Bool → Finset E} {P : Equiv.Perm E}

def weight (D : Layout I E) (X : Bool → Finset E) (P : Equiv.Perm E)
    (F J : Bool → Finset E) (r : Fin 3) : E → ℕ :=
  D.use false (X false) P (F false) (J false) r +
  D.use true (X true) P (F true) (J true) r

theorem weight_eq (s : Bool) (r : Fin 3) :
    D.weight X P F J r = D.use s (X s) P (F s) (J s) r +
      D.use (!s) (X (!s)) P (F (!s)) (J (!s)) r := by
  cases s <;> simp [weight,add_comm]

variable (h : ∀ s, D.Repair s (X s) (X (!s)) P (F s) (J s))

include h in
theorem connected [Fintype I] (r : Fin 3) (f : I → Bool)
    (hf : ∀ e, 0 < D.weight X P F J r e → f (D.a e).1 = f (D.b e).1) (i j : I) :
    f i = f j := by
  have he (s) (e) (hp : 0 < D.use s (X s) P (F s) (J s) r e) :
      f (D.a e).1 = f (D.b e).1 := by
    apply hf
    rw [weight_eq s,Pi.add_apply]
    omega
  have hh (s) := (h s).first.use_connected (h s).along (F s) (J s) r f (he s)
  obtain ⟨s,hs⟩ : ∃ s : Bool, r = primary s ∨ r = 2 := by
    fin_cases r
    · exact ⟨false,.inl rfl⟩
    · exact ⟨true,.inl rfl⟩
    · exact ⟨false,.inr rfl⟩
  obtain ⟨e,hs',hp⟩ := (h s).crosses hs
  have hr (k : I) : f k = f (D.a e).1 := by
    have alt : ∀ a b c : Bool, a ≠ b → c = a ∨ c = b := by decide
    rcases alt _ _ (D.side k) hs' with hka|hkb
    · exact hh _ _ _ hka rfl
    exact (hh _ _ _ hkb rfl).trans (he s e hp).symm
  exact (hr i).trans (hr j).symm

variable [Fintype E]

/-- The contacts from each choice have total multiplicity two. -/
theorem all_even (D : Layout I E) (X : Bool → Finset E) (P : Equiv.Perm E)
    (F J : Bool → Finset E) (f : I × Bool → ZMod 2) :
    ∑ r, D.value (D.weight X P F J r) f = 0 := by
  unfold value
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  simp only [← sum_mul,← Nat.cast_sum,weight,Pi.add_apply,sum_add_distrib,use_sum]
  have hd : (2 : ZMod 2) = 0 := by decide
  simp [hd]

include h

theorem on_side {i : I} {s : Bool} (hi : D.side i = s) :
    D.value (D.weight X P F J (primary s)) (onBlocks (mark i)) = 0 ∧
    D.value (D.weight X P F J (primary (!s))) (onBlocks (mark i)) = 0 := by
  rw [weight_eq s, weight_eq s, value_add, value_add, value_primary, value_primary,
    (h s).secondary,(h s).blocks i hi]
  constructor
  · rw [(h s).first.even_at hi,zero_add]
    have hh := (h (!s)).local_only (onBlocks (mark i)) (by
      intro p hp
      have hne : i ≠ p.1 := by
        rintro he
        rw [← he,hi] at hp
        cases s <;> contradiction
      simp [onBlocks,mark,hne])
    simpa using hh
  · exact (show ∀ a b : ZMod 2, a+b+a+b = 0 by decide) _ _

theorem at_port (i : I) :
    ∃ r b, D.value (D.weight X P F J r) (hit (i,b)) = 1 := by
  let s := D.side i
  obtain ⟨b,hb⟩ := (h s).first.witness (h s).along (h s).spare (show D.side i = s from rfl)
  rcases hb with h1|⟨h0,hb'⟩
  · refine ⟨primary s,b,?_⟩
    rw [weight_eq s,value_add,value_primary,h1]
    have hh := (h (!s)).local_only (hit (i,b)) (by
      intro p hp
      have hne : (i,b) ≠ p := by
        intro eq
        rw [← eq] at hp
        change s = !s at hp
        exact absurd hp ((show ∀ t : Bool, t ≠ !t by decide) s)
      simp [hit,hne])
    simpa using hh
  · refine ⟨primary (!s),b,?_⟩
    have hj : (∑ e ∈ J s, D.test (hit (i,b)) e) = 0 :=
      sum_eq_zero fun e he => h0 _ (mem_filter.mp ((h s).subJ he)).1
    rw [weight_eq s,value_add,value_primary,(h s).secondary,hj,zero_add]
    exact (h s).ports _ hb'

theorem even_block (i : I) (r : Fin 3) :
    D.value (D.weight X P F J r) (onBlocks (mark i)) = 0 := by
  have all := D.all_even X P F J (onBlocks (mark i))
  rw [Fin.sum_univ_three] at all
  have he := on_side h (i := i) rfl
  cases hs : D.side i <;> rw [hs] at he <;> norm_num [primary] at he <;>
    simp [he.1,he.2] at all <;> fin_cases r <;> first | exact he.1 | exact he.2 | exact all

theorem all_blocks [Fintype I] (r : Fin 3) (f : I → ZMod 2) :
    D.value (D.weight X P F J r) (onBlocks f) = 0 := by
  have h1 (e : E) : D.test (onBlocks f) e =
      ∑ i, D.test (onBlocks (mark i)) e * f i := by
    simp [test,onBlocks,mark,add_mul,sum_add_distrib,ite_mul]
  unfold value
  simp_rw [h1,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_mul]
  exact (congrArg (· * f i) (even_block h i r)).trans (zero_mul _)

theorem visits (i : I) :
    (∑ r, if D.value (D.weight X P F J r) (hit (i,true)) = 0 then 2 else 1 : ℕ) = 4 := by
  let u (r : Fin 3) := D.value (D.weight X P F J r) (hit (i,true))
  obtain ⟨r,b,hr⟩ := at_port h i
  have hu : u r = 1 := by
    cases b
    · have he := even_block h i r
      change D.value _ (onBlocks (fun j => if i = j then 1 else 0)) = 0 at he
      rw [← hit_split] at he
      have add (g k) : D.value (D.weight X P F J r) (g + k) =
          D.value (D.weight X P F J r) g + D.value (D.weight X P F J r) k := by
        unfold value
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        simp only [test,Pi.add_apply,mul_add]
        abel
      rw [add,hr] at he
      exact (show ∀ z : ZMod 2, 1 + z = 0 → z = 1 by decide) _ he
    · exact hr
  have hs : ∑ j, u j = 0 := D.all_even X P F J _
  rw [Fin.sum_univ_three] at hs ⊢
  have d : ∀ a b c : ZMod 2, a + b + c = 0 → a = 1 ∨ b = 1 ∨ c = 1 →
      ((if a = 0 then 2 else 1) + (if b = 0 then 2 else 1) +
        (if c = 0 then 2 else 1) : ℕ) = 4 := by decide
  apply d _ _ _ hs
  fin_cases r
  · exact .inl hu
  · exact .inr (.inl hu)
  · exact .inr (.inr hu)

end
end Graft.Layout
