import BypassGraph
import PairLift

/-!
# Restore the path and the two stars

Give p and q the color of the shortcut. Parity at either middle vertex
determines the color of the middle edge. The two choices coincide
by parity at the vertex of the smaller graph.
-/

namespace RailBridge.Paired.Bypass
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {t v : V} {e p q : E} {i j : Rest v}
    (h : Bypass g t v e p q i j)

include h

theorem ends : ((g e).1 = t ∧ (g e).2 = v) ∨ ((g e).1 = v ∧ (g e).2 = t) :=
  star_inter_ends h.tv (mem_inter.mpr h.middle)

theorem remote (a : Rest v) (ha : a.val ≠ t) : e ∉ star g a.val := by
  rcases h.ends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    simp [star,h₁,h₂,ha.symm,Ne.symm a.property]

omit h [Fintype E] [DecidableEq V] in
private theorem star_sum {S : Finset E} {k : E} (he : e ∈ S) (hk : k ∈ S) (hn : e ≠ k)
    {x y : E → Bool} (hx : ∀ d ∈ S \ {e,k}, x d = y d) :
    (∑ d ∈ S, (x d).toNat) =
      (∑ d ∈ S \ {e,k}, (y d).toNat) + ((x e).toNat + (x k).toNat) := by
  rw [← sum_sdiff (f := fun d => (x d).toNat)
    (show ({e,k} : Finset E) ⊆ S by simp [insert_subset_iff,he,hk]),sum_pair hn]
  exact congrArg (· + _) (sum_congr rfl fun d hd => congrArg Bool.toNat (hx d hd))

theorem lift {y : E → Bool} (hy : Parity h.graph y) :
    ∃ x : E → Bool, Parity g x ∧ x p = y p ∧ x q = y p ∧
      (∀ d, d ≠ e → x d = y (port p q d)) ∧
      (x e = x p ↔ Even (∑ d ∈ star g t \ {e,p}, (y d).toNat)) := by
  let A := ∑ d ∈ star g t \ {e,p}, (y d).toNat
  let B := ∑ d ∈ star g v \ {e,q}, (y d).toNat
  let b := decide ((A + (y p).toNat) % 2 = 1)
  let x (d) := if d = e then b else y (port p q d)
  have he : x e = b := by simp [x]
  have hp : x p = y p := by simp [x,port,h.ep.symm]
  have hq : x q = y p := by simp [x,port,h.eq'.symm]
  have hx (d) (hd : d ≠ e) : x d = y (port p q d) := by simp [x,hd]
  have hA : Even (A + (b.toNat + (y p).toNat)) := by
    rw [Nat.even_iff]
    by_cases hb : (A + (y p).toNat) % 2 = 1 <;> simp [b,hb] <;> omega
  have hsum : Even (A + B) := by
    have hs := hy ⟨t,h.tv⟩
    rw [h.at_middle,sum_union h.disjoint] at hs
    exact hs
  refine ⟨x,?_,hp,hq,hx,?_⟩
  · intro a
    by_cases ht : a = t
    · subst a
      have h₁ (d) (hd : d ∈ star g t \ {e,p}) : x d = y d := by
        have he' : d ≠ e := fun he => (mem_sdiff.mp hd).2 (mem_insert.mpr (.inl he))
        have hq' : d ≠ q := fun hq => h.last.1 (hq ▸ (mem_sdiff.mp hd).1)
        simp [x,he',port,hq']
      rw [star_sum h.middle.1 h.first.1 h.ep h₁,he,hp]
      exact hA
    by_cases hv : a = v
    · subst a
      have h₂ (d) (hd : d ∈ star g v \ {e,q}) : x d = y d := by
        have he' : d ≠ e := fun he => (mem_sdiff.mp hd).2 (mem_insert.mpr (.inl he))
        have hq' : d ≠ q := fun hq => (mem_sdiff.mp hd).2 (by simp [hq])
        simp [x,he',port,hq']
      rw [star_sum h.middle.2 h.last.2 h.eq' h₂,he,hq]
      change Even (B + (b.toNat + (y p).toNat))
      rw [Nat.even_iff] at hA hsum ⊢
      omega
    have ha := hy ⟨a,hv⟩
    rw [← h.port_star ⟨a,hv⟩ ht,sum_image (h.port_inj ⟨a,hv⟩ ht)] at ha
    refine (sum_congr rfl (s₁ := star g a) (f := fun d => (x d).toNat)
      (g := fun d => (y (port p q d)).toNat) (fun d hd => congrArg Bool.toNat
        (hx d (fun he => h.remote ⟨a,hv⟩ ht (he ▸ hd))))).symm ▸ ha
  rw [he,hp]
  change b = y p ↔ Even A
  rw [Nat.even_iff] at hA ⊢
  cases hb : b <;> cases hd : y p <;> simp [hb,hd] at hA ⊢ <;> omega

#print axioms lift

end
end RailBridge.Paired.Bypass
