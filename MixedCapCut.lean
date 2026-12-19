import MixedActive
import MixedSpread
import MixedChanges

/-!
# Cut bounds for cycles of different lengths

On a cut with fewer than twelve sides, each complementary choice
uses a positive even number of sides. Thus each such cut has four or more sides.
-/

namespace CyclePorts

open Finset RailBridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (site : E × Bool → V)

    (C : Equiv.Perm (E × Bool))
    (hc : ∀ i j, site i = site j ↔ C.SameCycle i j)

include hc in
theorem mixed_boundary
    (hdeg : ∀ v, 3 ≤ (nearSite site v).card)
    (hi : ∀ p q, site p = site q → nearPort site p = nearPort site q → p = q)
    (hn : ∀ v, v ∉ nearSite site v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 →
      ∃ v ∈ T, (T ∩ nearSite site v).card ≤ 1)
    (hsep : ∀ A B : Finset V, Disjoint A B →
      (∀ v ∈ A, Disjoint (nearSite site v) B) → 4 ≤ A.card → 4 ≤ B.card →
      6 ≤ (A ∪ B)ᶜ.card)
    (D : Finset E)
    (hd : ∀ v, 2 ≤ (univ.filter fun j : E × Bool => site j = v ∧ j.1 ∉ D).card)
    (P : Finset (E × Bool))
    (hpair : ∀ i, portDegree C P (i,false) + portDegree C P (i,true) = 2)
    (hpar : ∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ D then 0 else 1)
    (g : E → Bool) (hf : ∃ i j, g i ≠ g j)
    (hkeep : ∀ j ∈ P, g j.1 = g (C j).1) :
    12 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
  obtain ⟨he,h2⟩ := mixed_active site C hc D hd P hpair hpar g hf hkeep
  exact mixed_changes site C hc g
    (mixed_spread site hdeg hi hn hg hsep D g he h2)

theorem four_of_complements (D : Finset E) (S : Finset (E × Bool))
    (hs : ∀ P ∈ ({S,Sᶜ} : Finset (Finset (E × Bool))),
      (∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ D then 0 else 1) ∧
      ∀ g : E → Bool, (∃ i j, g i ≠ g j) → (∀ j ∈ P, g j.1 = g (C j).1) →
        12 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card)
    (g : E → Bool) (hf : ∃ i j, g i ≠ g j) :
    4 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
  by_contra! h
  have htwo (P : Finset (E × Bool)) (hp : P ∈ ({S,Sᶜ} : Finset (Finset (E × Bool)))) :
      2 ≤ (P.filter fun j => g j.1 ≠ g (C j).1).card := by
    obtain ⟨a,ha⟩ := even_side_cut C P D g (hs P hp).1
    by_contra! hlt
    have hempty := card_eq_zero.mp (show (P.filter fun j => g j.1 ≠ g (C j).1).card = 0
      by omega)
    apply (by omega : ¬12 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card)
    refine (hs P hp).2 g hf fun j hj => ?_
    by_contra hne
    have hm : j ∈ P.filter fun p => g p.1 ≠ g (C p).1 := mem_filter.mpr ⟨hj,hne⟩
    simp [hempty] at hm
  have ha := htwo S (by simp)
  have hb := htwo Sᶜ (by simp)
  rw [card_filter] at ha hb h
  rw [← sum_add_sum_compl S] at h
  omega

#print axioms mixed_boundary
#print axioms four_of_complements

end CyclePorts
