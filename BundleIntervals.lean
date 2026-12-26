import BundleRows
import CapAlternation

/-!
# One interval at each end of a bundle

A cyclic permutation gives each order. Remove its last side.
The remaining sides form a path, also for an order of size one.
-/

namespace RailBridge.Bundle

open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V : Type} (P : Bool → Equiv.Perm V) (a : Bool → V)

/-- Internal sides. The last label has an exterior side instead. -/
abbrev Internal (a : Bool → V) := {p : V × Bool // p.1 ≠ a p.2}

def ends (e : Internal a) : V × V := (e.val.1,P e.val.2 e.val.1)

variable [Fintype V] [DecidableEq V]

def path (s : Bool) : Finset (Internal a) :=
  univ.filter fun e => e.val.2 = s

theorem path_compl : (path a false)ᶜ = path a true := by
  ext e
  simp [path]

theorem path_connected (s : Bool)
    (h : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      ∃ v, f v = true ∧ f (P s v) = false) :
    Connected (ends P a) (path a s) := by
  intro f hf v w
  by_contra hn
  apply constant_of_cycle_eq_off (P s) h (a s) f _ ⟨v,w,hn⟩
  exact fun x hx => hf ⟨(x,s),hx⟩ (by simp [path])

private theorem path_sum {M : Type} [AddCommMonoid M] (s : Bool) (f : V → M) :
    ∑ e ∈ path a s, f e.val.1 = ∑ v ∈ univ.erase (a s), f v := by
  refine sum_bij' (fun e _ => e.val.1) (fun v hv => ⟨(v,s),(mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_ ?_
  · intro e he
    have hh : e.val.2 = s := (mem_filter.mp he).2
    exact mem_erase.mpr ⟨by change e.val.1 ≠ a s; rw [← hh]; exact e.property,mem_univ _⟩
  · intros
    simp [path]
  · intro e he
    exact Subtype.ext (Prod.ext rfl (mem_filter.mp he).2.symm)
  · intros; rfl
  intros; rfl

theorem path_size (s : Bool) : (path a s).card + 1 = Fintype.card V := by
  have h := path_sum a s (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h
  rw [h,card_erase_add_one (mem_univ _),card_univ]

private def flag (F : Finset (Internal a)) (s : Bool) (v : V) : 𝔽 :=
  if h : v ≠ a s then (if ⟨(v,s),h⟩ ∈ F then 1 else 0) else 0

private theorem hit_path (F : Finset (Internal a)) (s : Bool) (v : V) :
    hit (ends P a) (F ∩ path a s) v =
      flag a F s v + flag a F s ((P s).symm v) := by
  let f (u : V) : 𝔽 := if u = v then 1 else 0
  let w (u : V) := flag a F s u * (f u + f (P s u))
  have hw : w (a s) = 0 := by simp [w,flag]
  unfold hit
  rw [← Binary.star_value]
  calc
    _ = ∑ e ∈ path a s, w e.val.1 := by
      rw [path,sum_filter]
      refine sum_congr rfl ?_
      rintro ⟨⟨u,t⟩,hu⟩ _
      change u ≠ a t at hu
      by_cases hh : t = s
      · subst t
        simp [ends,Binary.diff,CharTwo.sub_eq_add,w,f,flag,hu]
      simp [hh]
    _ = ∑ u, w u := by
      rw [path_sum,← sum_erase_add univ w (mem_univ (a s)),hw,add_zero]
    _ = _ := by
      simp [w,f,mul_add,mul_ite,sum_add_distrib,Equiv.apply_eq_iff_eq_symm_apply]

private theorem hit_all (s : Bool) (v : V) :
    hit (ends P a) (path a s) v = (if v = a s then 1 else 0) +
      (if (P s).symm v = a s then 1 else 0) := by
  have hh := hit_path P a univ s v
  rw [univ_inter] at hh
  rw [hh]
  have hf (x : V) : flag a univ s x = 1 + if x = a s then 1 else 0 := by
    by_cases h : x = a s <;> simp [flag,h,CharTwo.add_self_eq_zero]
  rw [hf,hf,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]

private def useSide (F D : Finset (Internal a)) (z : V × Bool) : ℕ :=
  if h : z.1 ≠ a z.2 then
    if ⟨z,h⟩ ∈ F then 1 else if ⟨z,h⟩ ∈ D then 2 else 0
  else 0

omit [Fintype V] in
private theorem use_cast (F D : Finset (Internal a)) (s : Bool) (v : V) :
    (useSide a F D (v,s) : 𝔽) = flag a F s v := by
  simp only [useSide,flag]
  split_ifs <;> simp [ZMod.natCast_self,show (2 : 𝔽) = 0 by decide]

private theorem toggle (i : Row) (s : Bool) (b c : Prop) [Decidable b] [Decidable c] :
    (if i.1 ≠ 0 ∧ b then 1 else 0 : 𝔽) +
      (if start i s then ((if b then 1 else 0) + (if c then 1 else 0)) else 0) +
      (if b ∧ finish i s = true then 1 else 0) + (if c ∧ start i s = true then 1 else 0) = 0 := by
  by_cases hi : i.1 = 0 <;> cases hs : start i s <;> by_cases hb : b <;> by_cases hc : c <;>
    simp only [finish,hi,hs,hb,hc,ne_eq] <;> decide

/-- The function f counts only internal sides. Insert the two exterior
bits at the first and last labels to recover the split parity p. -/
theorem interval_rows (h : ∀ s (u : V → Bool), PathSubtour.Nonconstant u →
    ∃ v, u v = true ∧ u (P s v) = false) :
    ∃ (f : Row → V × Bool → ℕ) (p : Fin 3 → V → 𝔽),
      (∀ i s, f i (a s,s) = 0) ∧
      (∀ i z, f i z ≤ 2) ∧ (∀ z, ∑ i, f i z ≤ 8) ∧
      (∀ i (u : V → Bool), (∀ v s, 0 < f i (v,s) → u v = u (P s v)) → ∀ v w, u v = u w) ∧
      (∀ v, (∑ j, if p j v = 1 then 1 else 0 : ℕ) = 2) ∧
      (∀ i s v, (f i (v,s) : 𝔽) + (f i ((P s).symm v,s) : 𝔽) +
        (if v = a s ∧ finish i s = true then 1 else 0) +
        (if (P s).symm v = a s ∧ start i s = true then 1 else 0) = p i.1 v) := by
  haveI : Nonempty V := ⟨a false⟩
  obtain ⟨F,D,p,hc,hb,hq,h₁,h₂⟩ := rows (path_connected P a false (h false))
    (by rw [path_compl]; exact path_connected P a true (h true))
    (path_size a false) (by rw [path_compl]; exact path_size a true) (a false) (a true)
  rw [path_compl] at h₂
  refine ⟨fun i => useSide a (F i) (D i),p,?_,?_,?_,?_,hq,?_⟩
  · intro i s
    simp [useSide]
  · intro i z
    dsimp only [useSide]
    split_ifs <;> decide
  · intro z
    by_cases hz : z.1 ≠ a z.2
    · let e : Internal a := ⟨z,hz⟩
      calc
        _ ≤ copies F e + 2 * copies D e := by
          rw [copies,copies,mul_sum,← sum_add_distrib]
          refine sum_le_sum fun i _ => ?_
          simp only [useSide,dif_pos hz,e]
          split_ifs <;> decide
        _ ≤ 8 := by have := hb e; omega
    simp [useSide,hz]
  · intro i u hu
    apply hc i u
    rintro ⟨⟨v,s⟩,hv⟩ he
    apply hu v s
    change v ≠ a s at hv
    simp only [useSide,dif_pos hv]
    rcases mem_union.mp he with he | he
    · simp [he]
    simp [he]
    split <;> decide
  intro i s v
  have he : hit (ends P a) (F i ∩ path a s) v = p i.1 v +
      (if i.1 ≠ 0 ∧ v = a s then 1 else 0) +
      (if start i s then hit (ends P a) (path a s) v else 0) := by
    cases s
    · exact h₁ i v
    exact h₂ i v
  rw [use_cast,use_cast,← hit_path,he,hit_all]
  rw [add_assoc (p _ _),add_assoc (p _ _),add_assoc (p _ _),toggle,add_zero]

#print axioms path_connected
#print axioms interval_rows

end
end RailBridge.Bundle
