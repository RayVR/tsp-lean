import LinkPaths.Fill

/-!
# Distinct colors on disjoint sets of edges

A marked set can have two edges in the graph after removal of the
reserve. The other marked sets have at most one edge each there.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E I J : Type} [Fintype E] [DecidableEq E] [DecidableEq I] [Fintype I]
    {g : E → V × V} {p : E → I} {D : Finset E}
    {A : J → Finset E} {R : Finset E}

/-- The reserve can include edges of several marked sets.
Only those sets that still have two edges require exchanges. -/
theorem distinct (K : Finset J)
    (hp : ∀ i, Connected g (Rᶜ.filter fun e => p e = i))
    (hd : ∀ i j, ∀ e ∈ A i, e ∈ A j → i = j)
    (hs : ∀ j, (A j).card ≤ Fintype.card I)
    (h₂ : ∀ j ∈ K, (A j \ R).card = 2)
    (h₁ : ∀ j ∉ K, (A j \ R).card ≤ 1)
    (hk : 2 * K.card ≤ (Fintype.card I - 1) * min (Fintype.card I) 4) :
    ∃ q : E → I, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      ∀ j, Set.InjOn q (A j) := by
  classical
  choose x y hn he using fun j : ↥K => card_eq_two.mp (h₂ _ j.property)
  let u (v : ↥K × Bool) := if v.2 then y v.1 else x v.1
  have hmem (j : ↥K) (t : Bool) : u (j,t) ∈ A j := by
    apply sdiff_subset (t := R)
    rw [he j]
    cases t <;> simp [u]
  have hu : Function.Injective u := by
    rintro ⟨i,t⟩ ⟨j,s⟩ h
    have eq : i = j := Subtype.ext (hd _ _ _ (hmem i t) (h.symm ▸ hmem j s))
    subst j
    cases t <;> cases s <;> simp [u,hn i,(hn i).symm] at *
  obtain ⟨q,hq,h⟩ := separate_pairs univ hu hp (by simpa using hk)
  refine fill_groups hq hd hs ?_
  intro j
  by_cases hj : j ∈ K
  · let z : ↥K := ⟨j,hj⟩
    have hne : q (x z) ≠ q (y z) := h z (mem_univ _)
    have hm : A j \ R = {x z,y z} := he z
    rw [hm,coe_insert,coe_singleton,Set.injOn_pair]
    exact fun heq => (hne heq).elim
  exact fun x hx y hy _ => card_le_one.mp (h₁ j hj) x hx y hy

#print axioms distinct

end
end RailBridge.Precolor
