import CapReturns
import PortKleinFlow

/-!
# Three connected rows from a nowhere-zero two-bit flow

On each triangle a translation avoids zero. Thus two sides
join its three labels in each row. Contract the triangles and
choose translations on the two remaining words.
-/

namespace RailBridge.CapWord
open Finset Binary Subdivision.LineCore Klein
noncomputable section

variable {E I J : Type} [Fintype E] [DecidableEq E] {R : Equiv.Perm (E × Bool)}
    {U : Word I (E × Bool)} {W : Word J (E × Bool)}

/-- Set the additive constant on each triangle to avoid the zero color.
All other cycles retain their colors. -/
theorem triangle_shift (x : E × Bool → Tint) (hx : ∀ p, x p ≠ x (R p)) :
    ∃ a : E × Bool → Tint, (∀ p, a p = a (R p)) ∧
      ∀ p ∈ trianglePorts R, x p + a p ≠ 0 := by
  let a := fun p => if p ∈ trianglePorts R then x p + x (R p) + x (R (R p)) else 0
  refine ⟨a,?_,?_⟩
  · intro p
    have he : R p ∈ trianglePorts R ↔ p ∈ trianglePorts R :=
      ⟨fun h => by simpa using trianglePorts_symm h,trianglePorts_apply⟩
    unfold a
    by_cases hp : p ∈ trianglePorts R
    · rw [if_pos hp,if_pos (he.mpr hp),(mem_filter.mp hp).2]
      ac_rfl
    rw [if_neg hp,if_neg (mt he.mp hp)]
  intro p hp
  unfold a
  rw [if_pos hp,← add_assoc,← add_assoc,twice,zero_add,Ne,clear]
  exact hx _

private theorem translate (h : Pair R U W) (x : E × Bool → Tint)
    (t u : Tint) (hx : ∀ p, x p ≠ x (R p)) :
    ∃ s : E × Bool → Tint, (∀ p, s p = s (R p)) ∧ (∀ i, s (U.pos i) = t) ∧
      (∀ j, s (W.pos j) = u) ∧ ∀ p ∈ trianglePorts R, x p + s p ≠ 0 := by
  obtain ⟨a,ha,hn⟩ := triangle_shift x hx
  let s := Function.extend (port U W) (Sum.elim (fun _ => t) (fun _ => u)) a
  have hl (i) : s (U.pos i) = t := h.inj.extend_apply _ _ (.inl i)
  have hr (j) : s (W.pos j) = u := h.inj.extend_apply _ _ (.inr j)
  have he (p) (hp : p ∈ trianglePorts R) : s p = a p := by
    apply Function.extend_apply'
    exact fun hn => (h.range p).mp hn hp
  refine ⟨s,?_,hl,hr,?_⟩
  · intro p
    by_cases hp : p ∈ trianglePorts R
    · rw [he p hp,he _ (trianglePorts_apply hp),ha]
    obtain ⟨i|j,rfl⟩ := (h.range p).mpr hp
    · change s (U.pos i) = s (R (U.pos i))
      rw [← h.left,hl,hl]
    change s (W.pos j) = s (R (W.pos j))
    rw [← h.right,hr,hr]
  intro p hp
  rw [he p hp]
  exact hn p hp

/-- Two of the three sides suffice in each row. -/
theorem triangle_links {c : E × Bool → Tint}
    (hc : ∀ p, c p ≠ c (R p)) (ht : ∀ p ∈ trianglePorts R, c p ≠ 0)
    (b : E × Bool → Fin 3) (r : Fin 3) {f : E → Bool}
    (hf : ∀ p ∈ trianglePorts R, 0 < useSide (c p) (b p) r → f p.1 = f (R p).1) :
    ∀ p ∈ trianglePorts R, f p.1 = f (R p).1 := by
  have he (p) (hp : p ∈ trianglePorts R) (ha : c p ≠ color r) : f p.1 = f (R p).1 :=
    hf p hp (by simp [useSide,ht p hp,ha])
  intro p hp
  by_cases ha : c p = color r
  · have h₁ := he _ (trianglePorts_apply hp) (by rw [← ha]; exact (hc p).symm)
    have h₂ := he _ (trianglePorts_apply (trianglePorts_apply hp)) (by
      have hm := hc (R (R p))
      rw [(mem_filter.mp hp).2,ha] at hm
      exact hm)
    rw [(mem_filter.mp hp).2] at h₂
    exact (h₁.trans h₂).symm
  exact he p hp ha

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- The flow test is exact on the graph of path labels. -/
theorem Pair.three_iff (h : Pair R U W)
    (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1).card) :
    SplitCover R 1 ↔ KleinFlow R := by
  refine ⟨necessary hR,?_⟩
  intro hf
  obtain ⟨z,x,hz,hx⟩ := potentials.mp hf
  have hn (p) : x p ≠ x (R p) := by
    intro he
    have hh := hx (R p)
    rw [Equiv.symm_apply_apply,he,twice] at hh
    exact hz _ hh.symm
  obtain ⟨A,hA,dA,q,hq⟩ := collapse R
  obtain ⟨t,u,b,d,hg⟩ := connect (h.cuts hq h4) hs ht
    (x := fun i => x (U.pos i)) (y := fun j => x (W.pos j))
    (by intro i; change x _ ≠ x (U.pos (U.next i)); rw [h.left]; exact hn _)
    (by intro j; change x _ ≠ x (W.pos (W.next j)); rw [h.right]; exact hn _)
  obtain ⟨s,he,hl,hr,ha⟩ := translate h x t u hn
  let c := fun p => x p + s p
  let B := Function.extend (port U W) (Sum.elim b d) (fun _ => 0)
  have hb (i) : B (U.pos i) = b i := h.inj.extend_apply _ _ (.inl i)
  have hd (j) : B (W.pos j) = d j := h.inj.extend_apply _ _ (.inr j)
  refine realize hR hz c ?_ B ?_
  · intro p
    unfold c
    rw [he (R.symm p),Equiv.apply_symm_apply,add_add_add_comm,twice,add_zero,hx]
  intro r f hF a v
  have hc (p) : c p ≠ c (R p) := by
    simp only [c,he p,ne_eq,add_left_inj]
    exact hn p
  obtain ⟨g,hq'⟩ := hq.lift f (triangle_links hc ha B r (fun p _ => hF p))
  rw [← hq',← hq']
  refine hg r g ?_ ?_ _ _
  · intro i hi
    simp only [fold,Function.comp_apply,h.left,hq']
    exact hF _ (by simpa only [c,hl,hb] using hi)
  intro j hj
  simp only [fold,Function.comp_apply,h.right,hq']
  exact hF _ (by simpa only [c,hr,hd] using hj)

#print axioms Pair.three_iff

end
end RailBridge.CapWord
