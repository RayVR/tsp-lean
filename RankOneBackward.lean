import RankOneIdentity

/-!
# Degree equations as singleton splits

A singleton split adds one to the distance from its vertex to each
other vertex. The right side increases by one for each copy.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem add_singletons (hn : 3 ≤ Fintype.card V) (L : Multiset (Finset V))
    (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ) (q : V → ℕ) :
    ∃ M : Multiset (Finset V), (∀ S ∈ M, S.Nonempty ∧ S ≠ univ) ∧
      (∀ a b, a ≠ b → lengthSum M a b = lengthSum L a b + q a + q b) ∧
      M.card = L.card + ∑ a, q a := by
  let P := (univ : Finset V).val.bind fun a => Multiset.replicate (q a) ({a} : Finset V)
  refine ⟨L + P,?_,?_,?_⟩
  · intro S hS
    rcases Multiset.mem_add.mp hS with hh|hh
    · exact hl S hh
    obtain ⟨a,_,ha⟩ := Multiset.mem_bind.mp hh
    obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp ha
    refine ⟨singleton_nonempty _,fun he => ?_⟩
    have h := congrArg Finset.card he
    simp at h
    omega
  · intro a b hab
    have h (v : V) : q v * across ({v} : Finset V) a b =
        (if a = v then q v else 0) + (if b = v then q v else 0) := by
      by_cases ha : a = v <;> by_cases hb : b = v <;> simp [across,ha,hb] at *
    simp only [lengthSum,P,Multiset.map_add,Multiset.sum_add,Multiset.map_bind,Multiset.sum_bind,
      Multiset.map_replicate,Multiset.sum_replicate,smul_eq_mul]
    change _ + ∑ v, q v * across ({v} : Finset V) a b = _
    simp [h,sum_add_distrib,add_assoc]
  · simp only [P,Multiset.card_add, Multiset.card_bind,Function.comp_def,Multiset.card_replicate]
    rfl

theorem round_of_tree (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k)
    (ht : ∀ M : Multiset (Finset V), (∀ S ∈ M, S.Nonempty ∧ S ≠ univ) →
      (∀ a b, Even (lengthSum M a b)) →
        ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (fun a b => ((halfDist M a b ⌈/⌉ k : ℕ) : ℝ)) x)
    (L : List (Finset V)) (h : V → ℕ) (b : ℕ)
    (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ) :
    objective (fun u v => ((coeff L h b u v / k : ℕ) : ℝ)) x ≤ ((rhs L h b / k : ℕ) : ℝ) := by
  let d (a : V) := depth (↑L) a + b + 2*h a
  let N := univ.sup d
  let q (a : V) := k*N - d a
  have hd (a : V) : depth (↑L) a + b + 2*h a + q a = k*N :=
    Nat.add_sub_of_le (le_trans (le_sup (f := d) (mem_univ a)) (Nat.le_mul_of_pos_left _ hk))
  obtain ⟨M,hm,hlen,hcard⟩ := add_singletons hn (↑L) (by simpa using hl) q
  rw [Multiset.coe_card] at hcard
  apply (complement_round_iff hx hk L h b N q M hl hd hlen hcard).mpr
  apply ht M hm
  intro a v
  by_cases ha : a = v
  · simp [ha,lengthSum,across]
  rw [hlen a v ha, Nat.even_iff]
  have he := length_depth L a v
  have h1 := hd a
  have h2 := hd v
  omega

#print axioms add_singletons
#print axioms round_of_tree
end
end HalfCuts
