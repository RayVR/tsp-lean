import RailPoint
import DirectedEuler

/-!
# Connect cycles by permitted switches

Identify the two outgoing labels of each permitted square.
An Euler circuit of this graph pairs each input with an output.
A permutation of two elements has only two possible orders.
-/

namespace RailBridge

open Finset DirectedGap RailMixture

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

theorem square_connect (a b : Equiv.Perm (V × Bool))
    (hb : ∀ v j, b (v, j) = a (v, !j)) (W : Finset V)
    (h : ∀ f : V × Bool → Bool, (∀ i, f i = f (a i)) →
      (∀ v ∈ W, f (v, false) = f (v, true)) → ∀ i j, f i = f j) :
    ∃ P : Finset V, P ⊆ W ∧
      ∀ f : V × Bool → Bool,
        (∀ i, f i = f (if i.1 ∈ P then b i else a i)) → ∀ i j, f i = f j := by
  let u := fun i : V × Bool => (i.1, if i.1 ∈ W then false else i.2)
  let q : V × Bool → Set.range u := Set.rangeFactorization u
  have hspan : Spanning (fun i => (q (a.symm i),q i)) (fun _ => 1) := by
    constructor
    · intro x
      simp only [flux, Nat.cast_one, one_mul, sum_sub_distrib]
      rw [Equiv.sum_comp a.symm (fun i => if x (q i) then (1 : ℤ) else 0)]
      exact sub_self _
    · intro x hx
      have hd : ∃ i, x (q i) ≠ x (q (a.symm i)) := by
        by_contra! hh
        obtain ⟨⟨_,i,rfl⟩,⟨_,j,rfl⟩,hne⟩ := hx
        apply hne
        apply h (fun i => x (q i)) _ _ i j
        · intro l
          simpa using (hh (a l)).symm
        intro v hv
        exact congrArg x (Subtype.ext (by simp [q,Set.rangeFactorization,u,hv]))
      have hy := transition_two a.symm (fun i => x (q i)) hd
      have he (i) : x (q (a.symm i)) ≠ x (q i) ↔ x (q i) ≠ x (q (a.symm i)) := ne_comm
      simp only [variation, he]
      exact_mod_cast hy
  obtain ⟨m,hm,hc⟩ := directed_euler _ hspan
  let t := m.trans a.symm
  have hi (i) : u (t i) = u i := congrArg Subtype.val (hm i)
  let P := univ.filter fun v => (t (v,false)).2
  have hx (i) : (t i).1 = i.1 := by
    have hfst := congrArg Prod.fst (hi i)
    exact hfst
  have ht (v) : (t (v,false)).2 ≠ (t (v,true)).2 := by
    intro he
    have hbad := t.injective (Prod.ext ((hx (v,false)).trans (hx (v,true)).symm) he)
    simp at hbad
  have hp (v) : v ∈ P ↔ (t (v,false)).2 = true := by simp [P]
  have ht' (v j) : t (v,j) = (v, if v ∈ P then !j else j) := by
    refine Prod.ext (hx _) ?_
    have hn := ht v
    cases j <;> simp only [hp] <;>
      cases h₀ : (t (v,false)).2 <;> cases h₁ : (t (v,true)).2 <;>
      simp [h₀,h₁] at hn ⊢
  refine ⟨P,?_,?_⟩
  · intro v hv
    refine Classical.byContradiction fun hne => ?_
    have he := hi (v,false)
    rw [ht'] at he
    simp [u,hv,hne] at he
  intro f hf
  apply hc
  rintro ⟨v,j⟩
  have he : m (v,j) = a (t (v,j)) := (a.apply_symm_apply _).symm
  rw [he,ht']
  by_cases hv : v ∈ P <;> simpa [hv,hb] using (hf (v,j)).symm

#print axioms square_connect

end RailBridge
