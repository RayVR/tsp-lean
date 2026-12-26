import AffineTours
import ParityTour

/-!
# Binary transport with one parity bit

The coordinate at one vertex records a constant bit and a vector of inputs.
A step has the same input at its two ends. A single seminorm charges the
minimum cost of steps for all lists of increments with sum zero.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V I J : Type} {c : V → V → ℝ}

private theorem edge_pair (X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)) (v r : V) (a : I → 𝔽) :
    X v a + X r a + (X v 0 + X r 0) = (X v).linear a + (X r).linear a := by
  rw [add_add_add_comm,← difference (X v) a 0,← difference (X r) a 0,add_zero]

variable [Fintype V] [Fintype I]

/-- One price table gives the exact transport cost for all balanced inputs. -/
theorem transport_length (r : V) (hc : ∀ u v, 0 ≤ c u v)
    (X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)) :
    ∃ L : AddGroupSeminorm (J → 𝔽), Short c L X ∧
      ∀ d : V → I → 𝔽, (∑ v, d v) = 0 →
        ∃ P : Finset (V × V × (I → 𝔽)),
          (∑ e ∈ P, (X e.1 e.2.2 + X e.2.1 e.2.2)) = (∑ v, (X v).linear (d v)) ∧
          (∑ e ∈ P, c e.1 e.2.1) = L (∑ v, (X v).linear (d v)) := by
  classical
  let Y (e : V × V × (I → 𝔽)) := X e.1 e.2.2 + X e.2.1 e.2.2
  obtain ⟨L,hl,ht⟩ := length_exists Y (w := fun e => c e.1 e.2.1) (fun e => hc _ _)
  refine ⟨L,fun u v a => hl (u,v,a),fun d hd => ht _ ?_⟩
  let f (q : V × Bool) := (q.1,r,if q.2 then d q.1 else 0)
  obtain ⟨P,hP⟩ := represent Y f univ
  refine ⟨P,hP.trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Y,f,if_true,Bool.false_eq_true,if_false,edge_pair]
  rw [sum_add_distrib,← map_sum,hd,map_zero,add_zero]

variable [DecidableEq V]

/-- The affine map at v puts the block (1,a) at v and zero elsewhere. -/
def block (I : Type) (v : V) : (I → 𝔽) →ᵃ[𝔽] (Option I × V → 𝔽) where
  toFun a j := if j.2 = v then j.1.elim 1 a else 0
  linear :=
    { toFun := fun a j => if j.2 = v then j.1.elim 0 a else 0
      map_add' := by
        intro a b
        funext ⟨i,u⟩
        cases i <;> by_cases he : u = v <;> simp [he]
      map_smul' := by
        intro k a
        funext ⟨i,u⟩
        cases i <;> by_cases he : u = v <;> simp [he] }
  map_vadd' := by
    intro p a
    change (fun j : Option I × V => if j.2 = v then j.1.elim 1 (a + p) else 0) = _
    funext ⟨i,u⟩
    change (if u = v then i.elim 1 (a + p) else 0) =
      (if u = v then i.elim 0 a else 0) + (if u = v then i.elim 1 p else 0)
    cases i <;> by_cases he : u = v <;> simp [he]

#print axioms transport_length

private def test (i : Option I) (f : V → 𝔽) : (Option I × V → 𝔽) →+ 𝔽 where
  toFun y := ∑ v, f v * y (i,v)
  map_zero' := by simp
  map_add' := by intro a b; simp [mul_add,sum_add_distrib]

omit [Fintype I] in
private theorem test_block (i : Option I) (f : V → 𝔽) (v : V) (t : I → 𝔽) :
    test i f (block I v t) = f v * i.elim 1 t := by
  change (∑ u, f u * (if u = v then i.elim 1 t else 0)) = _
  simp [mul_ite]

omit [Fintype I] in
private theorem test_linear (i : Option I) (f : V → 𝔽) (v : V) (t : I → 𝔽) :
    test i f ((block I v).linear t) = f v * i.elim 0 t := by
  change (∑ u, f u * (if u = v then i.elim 0 t else 0)) = _
  simp [mul_ite]

omit [Fintype I] in
/-- The first column tests parity. Each other column tests one prescribed boundary. -/
theorem balance {E : Type} [Fintype E] {g : E → V × V} {t : E → I → 𝔽} {d : V → I → 𝔽}
    (h : (∑ e, (block I (g e).1 (t e) + block I (g e).2 (t e))) =
      ∑ v, (block I v).linear (d v)) (i : Option I) (f : V → 𝔽) :
    (∑ e, (f (g e).1 + f (g e).2) * i.elim 1 (t e)) = ∑ v, f v * i.elim 0 (d v) := by
  simpa only [map_sum,map_add,test_block,test_linear,add_mul] using congrArg (test i f) h

/-- The row sum at a vertex is the full local demand. -/
theorem block_length (r : V) (hc : ∀ u v, 0 ≤ c u v) (I : Type) [Fintype I] :
    ∃ L : AddGroupSeminorm (Option I × V → 𝔽), Short c L (block I) ∧
      ∀ d : V → I → 𝔽, (∑ v, d v) = 0 →
        ∃ (E : Type) (_ : Fintype E) (g : E → V × V) (t : E → I → 𝔽),
          (∀ i : Option I, ∀ f : V → 𝔽,
            (∑ e, (f (g e).1 + f (g e).2) * i.elim 1 (t e)) = ∑ v, f v * i.elim 0 (d v)) ∧
          (∑ e, c (g e).1 (g e).2) = L (∑ v, (block I v).linear (d v)) := by
  obtain ⟨L,hL,ht⟩ := transport_length r hc (block I)
  refine ⟨L,hL,fun d hd => ?_⟩
  obtain ⟨P,hP,hc⟩ := ht d hd
  rw [← sum_attach,attach_eq_univ] at hP hc
  exact ⟨↥P,inferInstance,fun e => (e.val.1,e.val.2.1),fun e => e.val.2.2,balance hP,hc⟩

#print axioms block_length

end
end RailBridge.Transport
