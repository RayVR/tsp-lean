import CapRepair
import PartitionCharge

/-!
# A cut condition for long cycles

Keep the choices on each triangle. Use the complement on all other cycles.
Let a cut contain no new edges. The two neighbors of a port can be across that cut.
At most one label of each triangle has this property.
-/

namespace RailBridge.Subdivision.LineCore
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

def longPorts (R : Equiv.Perm (I × Bool)) :=
  univ.filter fun p => R (R (R p)) ≠ p

theorem mem_longPorts (R : Equiv.Perm (I × Bool)) (p) :
    R p ∈ longPorts R ↔ p ∈ longPorts R := by simp [longPorts]

private theorem across {F : Finset (I × Bool)} (hF : CapComplement R F)
    {V : Type} {l : I → V}
    (hl : ∀ p, cycleChoice (longPorts R) F p = true → l p.1 = l (R p).1)
    (p) (hp : l p.1 ≠ l (R p).1) : p ∈ longPorts R ∩ F := by
  have h : p ∈ longPorts R := by
    by_contra hs
    have ht : R (R (R p)) = p := by simpa [longPorts] using hs
    have ha : p ∉ F := by
      intro he
      exact hp (hl p (by simp [cycleChoice,he,hs]))
    have hb : R p ∈ F := by
      by_contra hh
      have := hF.1 (R p)
      simp [portDegree,ha,hh] at this
    have hc : R (R p) ∈ F := by
      by_contra hh
      have hv : R.symm p = R (R p) := R.symm_apply_eq.mpr ht.symm
      have := hF.1 p
      simp [portDegree,ha,hv,hh] at this
    have he := hl (R p) (by simp [cycleChoice,hb,mem_longPorts,hs])
    have hf := hl (R (R p)) (by simp [cycleChoice,hc,mem_longPorts,hs])
    rw [ht] at hf
    exact hp (he.trans hf).symm
  refine mem_inter.mpr ⟨h,?_⟩
  by_contra hn
  exact hp (hl p (by simp [cycleChoice,h,hn]))

/-- A port has its two neighbors on the other side of the cut. -/
def Exposed (R : Equiv.Perm (I × Bool)) (f : I → Bool) (i : I) : Prop :=
  ∃ b, f i ≠ f (R (i,b)).1 ∧ f i ≠ f (R.symm (i,b)).1

private theorem full_at {F : Finset (I × Bool)} (hF : CapComplement R F)
    {f : I → Bool}
    (hl : ∀ p, cycleChoice (longPorts R) F p = true → f p.1 = f (R p).1)
    {p} (h : Exposed R f p.1) : p ∈ F ∧ R.symm p ∈ F := by
  obtain ⟨i,d⟩ := p
  obtain ⟨b,hb,hb'⟩ := h
  have ha := (mem_inter.mp (across hF hl (i,b) hb)).2
  have he := (mem_inter.mp (across hF hl (R.symm (i,b))
    (by rw [R.apply_symm_apply]; exact Ne.symm hb'))).2
  have hm : portDegree R F (i,b) = 2 := by simp [portDegree,ha,he]
  have hd : portDegree R F (i,d) = 2 := by
    cases d <;> cases b <;> first | exact hm | exact (hF.2 i).trans hm |
      exact (hF.2 i).symm.trans hm
  simp only [portDegree] at hd
  split_ifs at hd <;> simp_all


/-- Small cuts have a total budget of eight.
Each charge belongs to a label on the selected side of the cut. -/
def TriangleCharges (R : Equiv.Perm (I × Bool)) : Prop :=
  ∃ a : I → ℕ, (∑ i, a i) ≤ 8 ∧
    ∀ f : I → Bool, PathSubtour.Nonconstant f →
      (∀ p, R (R (R p)) = p → f p.1 = f (R p).1) →
      (∀ p, R (R (R p)) = p → Exposed R f p.1 → ¬ Exposed R f (R p).1) →
      8 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card +
        ∑ i ∈ univ.filter (fun i => f i = true), a i

theorem cover_of_triangle_charges [Nonempty I]
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : I × Bool => f p.1 ≠ f (R p).1).card)
    (h2 : ∀ p, R (R p) ≠ p) (hc : TriangleCharges R) :
    ∃ k, 0 < k ∧ SplitCover R k := by
  obtain ⟨a,ha,hs⟩ := hc
  refine cover_of_change hR h4 h2 (longPorts R) (mem_longPorts R) ?_
  intro F hF ht l hl
  by_cases hm : 1 < (univ.image l).card
  · have hh := partition_edges (fun p => (p.1,(R p).1)) l 8 a (by
      intro j hj ho
      let f := fun i => decide (l i = j)
      have hn : PathSubtour.Nonconstant f := by
        obtain ⟨u,_,hu⟩ := mem_image.mp hj
        obtain ⟨v,hv⟩ := ho
        exact ⟨u,v,by simp [f,hu,hv]⟩
      have hf (p) (h : cycleChoice (longPorts R) F p = true) :
          f p.1 = f (R p).1 := by simp only [f,hl p h]
      have hi (p) (hp : R (R (R p)) = p) : f p.1 = f (R p).1 := by
        by_contra h
        have hm := (mem_inter.mp (across hF hf p h)).1
        simp [longPorts,hp] at hm
      have hx (p) (hp : R (R (R p)) = p) (h : Exposed R f p.1)
          (h' : Exposed R f (R p).1) : False := by
        obtain ⟨h₁,h₂⟩ := full_at hF hf (p := p) h
        have h₃ := (full_at hF hf (p := R p) h').1
        rw [show R.symm p = R (R p) from R.symm_apply_eq.mpr hp.symm] at h₂
        exact ht p hp ⟨h₁,h₃,h₂⟩
      simpa only [f,decide_eq_true_eq] using hs f hn hi hx) hm
    have sub : (univ.filter fun p : I × Bool => l p.1 ≠ l (R p).1) ⊆
        ((longPorts R ∩ F).filter fun p => l p.1 ≠ l (R p).1) := by
      intro p hp
      have h := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨across hF hl p h,h⟩
    have := card_le_card sub
    dsimp only at hh
    omega
  · have hz : (univ.image l).card - 1 = 0 := by omega
    simp [hz]

#print axioms cover_of_triangle_charges
end
end RailBridge.Subdivision.LineCore
