import SplitPaths
import PartWidths

/-!
# Labels after deletion of a root

The vertices of a selected color have paths to each other before deletion.
If deletion gives two or more labels, each label must have two or more edges at the root.
Thus all four edges have this color. Each label gets two of them.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E J : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {e : Fin 4 → E} {b : Fin 4 → V} {r : V}
    {x : E → Bool} {l : V → J} {A : Finset V} {S : Finset E} {f : V → V}

theorem Ports.ends (he : Ports g e) :
    ∃ b : Fin 4 → V, ∀ j, g (e j) = (none,some (b j)) ∨ g (e j) = (some (b j),none) := by
  have hex (j : Fin 4) : ∃ v, g (e j) = (none,some v) ∨ g (e j) = (some v,none) := by
    have h : e j ∈ star g none := by rw [← he.2]; exact mem_image_of_mem _ (mem_univ j)
    rcases hh : g (e j) with ⟨_|v,_|w⟩ <;> simp [star,hh] at h ⊢
  exact Classical.axiomOfChoice hex

private theorem label_ports (he : Ports g e)
    (hb : ∀ j, g (e j) = (none,some (b j)) ∨ g (e j) = (some (b j),none))
    (hS : EvenState g S) (hf : Flat (interior g r) S f)
    (hc : ∀ z : Option V → Bool, Flat g S z → ∀ u ∈ A, ∀ v ∈ A, z (some u) = z (some v))
    (h : 1 < (A.image f).card) (t : V) (ht : t ∈ A.image f) :
    2 ≤ ((univ.filter fun j => e j ∈ S).filter fun j => f (b j) = t).card := by
  classical
  let z := Option.elim' false (fun v => decide (f v = t))
  have hn : ¬ Flat g S z := by
    intro hz
    obtain ⟨v,hv,heq⟩ := mem_image.mp ht
    apply not_le_of_gt h
    apply card_le_one.mpr
    intro u hu w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    have hall (k) (hk : k ∈ A) : f k = t := by
      simpa [z,heq] using hc z hz k hk v hv
    exact (hall a ha).trans (hall d hd).symm
  let D := (univ.filter fun j => e j ∈ S).filter fun j => f (b j) = t
  have bad (d : E) (hd : d ∈ S) (hz : z (g d).1 ≠ z (g d).2) : ∃ j ∈ D, e j = d := by
    have hroot : d ∈ star g none := by
      by_contra hm
      have hv := hf d hd
      rcases hg : g d with ⟨_|v,_|w⟩ <;> simp [interior,hg,star,z] at hm hv hz
      exact hz (by rw [hv])
    rw [← he.2] at hroot
    obtain ⟨j,_,rfl⟩ := mem_image.mp hroot
    refine ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,?_⟩,rfl⟩
    rcases hb j with h₁|h₁ <;> simpa [z,h₁] using hz
  apply le_of_not_gt
  intro hsmall
  have hle : D.card ≤ 1 := Nat.le_of_lt_succ hsmall
  obtain ⟨d,hd,hz⟩ : ∃ d ∈ S, z (g d).1 ≠ z (g d).2 := by
    by_contra! hall
    exact hn hall
  obtain ⟨j,hj,rfl⟩ := bad d hd hz
  apply hn
  apply last_edge hS z (e j) hd
  intro a ha hne
  by_contra hn'
  obtain ⟨k,hk,rfl⟩ := bad a ha hn'
  exact hne (congrArg e (card_le_one.mp hle k hk j hj))

/-- If active vertices have different labels, each part contains at most two port ends. -/
theorem two_port_labels [DecidableEq J] (he : Ports g e)
    (hb : ∀ j, g (e j) = (none,some (b j)) ∨ g (e j) = (some (b j),none))
    (hS : EvenState g S) (hf : Respects (interior g r) l S f)
    (hc : ∀ z : Option V → Bool, Flat g S z → ∀ u ∈ A, ∀ v ∈ A, z (some u) = z (some v))
    (h : 1 < (A.image f).card) :
    (A.image f).card = 2 ∧ (∀ j, e j ∈ S) ∧
      ∀ u : V, (univ.filter fun j => l (b j) = l u).card ≤ 2 := by
  let D := univ.filter fun j => e j ∈ S
  have hmin := label_ports he hb hS hf.1 hc h
  have hbound : (A.image f).card * 2 ≤ D.card := by
    rw [← smul_eq_mul,← sum_const]
    refine (sum_le_sum (s := A.image f) hmin).trans ?_
    rw [sum_card_fiberwise_eq_card_filter D (A.image f) (fun j => f (b j))]
    exact card_filter_le _ _
  have hD : D.card ≤ 4 := by simpa using card_le_univ D
  have hfull : D = univ := eq_univ_of_card D (by simp; omega)
  refine ⟨by omega,fun j => (mem_filter.mp (show j ∈ D by simp [hfull])).2,?_⟩
  intro u
  obtain ⟨t,ht,htn⟩ : ∃ t ∈ A.image f, t ≠ f u := by
    by_contra! ht
    exact (not_le_of_gt h) (card_le_one.mpr fun a ha c h' => (ht a ha).trans (ht c h').symm)
  have hsub : D.filter (fun j => f (b j) = t) ⊆ (univ.filter fun j => l (b j) = l u)ᶜ := by
    intro j hj
    apply mem_compl.mpr
    exact fun hl => htn ((mem_filter.mp hj).2.symm.trans (hf.2 _ _ (mem_filter.mp hl).2))
  have hs := (hmin t ht).trans (card_le_card hsub)
  rw [card_compl,Fintype.card_fin] at hs
  omega

#print axioms Ports.ends
#print axioms two_port_labels
end
end RailBridge.Paired
