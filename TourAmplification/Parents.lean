import TourAmplification.Spanning

/-!
# Three possible neighbors at each designated city

Choose one of three neighbors at each index. Repeated neighbors are
permitted. Every combination must span. An order of the cities gives
this property if each city except the first can choose only earlier cities.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


namespace Visits
variable {V E J : Type} [Fintype E] [Fintype J]
    {c : J → V} {g : E → V × V}
    {h : J → Fin 3 → V} {x w : E → ℝ} {s u : V}

/-- A nonconstant cut separates some center from all three choices. -/
def Access (c : J → V) (h : J → Fin 3 → V) : Prop :=
  ∀ f, Nonconstant f → ∃ j, ∀ i, f (c j) ≠ f (h j i)

/-- The choices are independent as far as connectivity is concerned. -/
theorem access_iff : Access c h ↔
    ∀ a : J → Fin 3, Spans (fun j => (c j,h j (a j))) (fun _ => 1) := by
  constructor
  · intro ha a f hf
    obtain ⟨j,hj⟩ := ha f hf
    have hp := single_le_sum (f := fun k => if f (c k) ≠ f (h k (a k)) then 1 else (0:ℕ))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact (show 0 < (if f (c j) ≠ f (h j (a j)) then 1 else (0:ℕ)) by simp [hj]).trans_le hp
  intro ha f hf
  by_contra! hn
  choose a ha' using hn
  have hz := ha a f hf
  simp [crossing,ha'] at hz

omit [Fintype J] in
/-- Take the first city on the other side of a cut from the root. -/
theorem ordered [Fintype V] (root : V) (rank : V → ℕ)
    (ho : ∀ v, v ≠ root → ∃ j, c j = v ∧ ∀ i, rank (h j i) < rank v) :
    Access c h := by
  classical
  intro f hf
  let S := univ.filter fun v => f v ≠ f root
  have hs : S.Nonempty := by
    obtain ⟨v,w,hvw⟩ := hf
    by_cases hr : f v = f root
    · exact ⟨w,mem_filter.mpr ⟨mem_univ _,hr ▸ hvw.symm⟩⟩
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  obtain ⟨v,hv,hmin⟩ := exists_min_image S rank hs
  have hr := (mem_filter.mp hv).2
  obtain ⟨j,rfl,hj⟩ := ho v (fun h => hr (congrArg f h))
  refine ⟨j,fun i he => ?_⟩
  exact (not_le.mpr (hj i)) (hmin _ (mem_filter.mpr ⟨mem_univ _,he ▸ hr⟩))

/-- Keep the ordinary edges. Each additional edge connects a new copy to a choice. -/
def options (g : E → V × V) (h : J → Fin 3 → V) :
    E ⊕ (J × Fin 3) → (V ⊕ J) × (V ⊕ J) :=
  Sum.elim (fun e => (.inl (g e).1,.inl (g e).2)) (fun a => (.inr a.1,.inl (h a.1 a.2)))

omit [Fintype E] in
theorem Access.forces (ha : Access c h) (g : E → V × V) (s u : V) :
    Forces c (options g h) s u := by
  classical
  intro f hf
  obtain ⟨j,hj⟩ := ha f hf
  let z : V ⊕ J → Bool := Sum.elim (fun _ => false) fun k => decide (k = j)
  refine ⟨z,?_,?_⟩
  · simp [copies,crossing,z]
  intro e he
  rcases e with e|⟨k,i⟩
  · simp [z,options] at he
  have hk : k = j := by simpa [z,options] using he
  subst k
  exact hj i

/-- A cut cannot distinguish the three choices at any one index. -/
def Fixed (h : J → Fin 3 → V) (f : V → Bool) : Prop :=
  ∀ j i, f (h j i) = f (h j 0)

/-- Only the cuts below the next integer need a test. -/
def Tests (g : E → V × V) (x : E → ℝ) (c : J → V) (h : J → Fin 3 → V)
    (s u : V) : Prop :=
  ∀ f, Nonconstant f → Fixed h f →
    mass g x f < (if f s = f u then 3 else 2) →
    crossing (fun j => (c j,h j 0)) (fun _ => 1) f % 2 =
      (if f s = f u then 0 else 1)

#print axioms access_iff
#print axioms ordered

end Visits
end
end TourAmplification
