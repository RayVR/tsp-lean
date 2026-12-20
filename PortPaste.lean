import PortBonus
import PortCost

/-!
# Charges across a two-edge cut

If the root edge crosses the cut, the other edge gets the two charges.
If the root stays on one shore, charge the two ports on the other shore.
The two new charges pay for four units of rank.
-/

namespace RailBridge.Ports
open Finset

variable {P J : Type} [DecidableEq P]
  {A : Finset P} {v t : P → P} {M : J → Finset P} {r x y : P}

theorem Frame.paste (h : Frame A v t M) (hr : r ∈ A)
    (f : P → Bool) (hf : f (v r) = true)
    (ho : out A v t f = {x,y}) (hne : x ≠ y) (hry : r ≠ y)
    (hB : ∃ a : P → ℕ, Charge (A.filter fun p => f (v p) = true)
      v (splice t x y) M r a)
    (hC : ∃ b : P → ℕ, Charge (A.filter fun p => (!f (v p)) = true)
      v (splice t (t x) (t y)) M (t x) b) :
    ∃ a : P → ℕ, Charge A v t M r a := by
  let B := A.filter fun p => f (v p) = true
  let C := A.filter fun p => (!f (v p)) = true
  obtain ⟨a,ha⟩ := hB
  obtain ⟨b,hb⟩ := hC
  have hx := mem_filter.mp (show x ∈ out A v t f by simp [ho])
  have hy := mem_filter.mp (show y ∈ out A v t f by simp [ho])
  have hxb : x ∈ B := mem_filter.mpr ⟨hx.1,hx.2.1⟩
  have hyb : y ∈ B := mem_filter.mpr ⟨hy.1,hy.2.1⟩
  have hxc : t x ∈ C := mem_filter.mpr ⟨h.closed _ hx.1, by simp [hx.2.2]⟩
  have hyc : t y ∈ C := mem_filter.mpr ⟨h.closed _ hy.1, by simp [hy.2.2]⟩
  have htx := h.inv x hx.1
  have hty := h.inv y hy.1
  have htne : t x ≠ t y := fun e => hne (htx.symm.trans ((congrArg t e).trans hty))
  have hno : out A v t (fun u => !f u) = {t x,t y} := by
    simp [h.out_not, ho]
  have hs := h.separate ho hne
  have hts := h.separate hno htne
  have hb0 (p) (hp : p ∈ C) (he : v p = v (t x) ∨ v p = v (t y)) : b p = 0 :=
    hb.root p hp (by simpa only [splice_left] using he)
  let a' := fun p => if r = x then (if p = y then 2 else a p) else a p
  let b' := fun p => if p = t y then 2 else if r = x then b p
    else if p = t x then 2 else b p
  have hb' (p) (hp : p ∈ C) : b' p ≤ 2 := by
    unfold b'
    split_ifs <;> first | exact le_rfl | exact hb.bound p hp
  have ha' (p) (hp : p ∈ B) : a' p ≤ 2 := by
    unfold a'
    split_ifs <;> first | exact le_rfl | exact ha.bound p hp
  have hroot (p) (hp : p ∈ A) (he : v p = v r ∨ v p = v (t r)) :
      (if f (v p) then a' p else b' p) = 0 := by
    by_cases e : r = x
    · subst r
      rcases he with he | he
      · have hn : p ≠ y := fun e => hs (he.symm.trans (congrArg v e))
        have ht : f (v p) = true := by rw [he,hf]
        have hz := ha.root p (mem_filter.mpr ⟨hp,ht⟩) (.inl he)
        simp [ht,a',hn,hz]
      · have hn : p ≠ t y := fun e => hts (he.symm.trans (congrArg v e))
        have ht : f (v p) = false := by rw [he,hx.2.2]
        have hz := hb0 p (mem_filter.mpr ⟨hp,by simp [ht]⟩) (.inl he)
        simp [ht,b',hn,hz]
    · have ht : f (v (t r)) = true := by
        by_contra! hn
        have hm : r ∈ out A v t f := mem_filter.mpr ⟨hr,hf,by simpa using hn⟩
        simp [ho,e,hry] at hm
      have he' : f (v p) = true := he.elim (fun h => h ▸ hf) (fun h => h ▸ ht)
      have hz := ha.root p (mem_filter.mpr ⟨hp,he'⟩) (by rwa [splice_other t e hry])
      simp [he',a',e,hz]
  refine ⟨fun p => if f (v p) then a' p else b' p, ?_, ?_, hroot, ?_⟩
  · intro p hp
    split
    · exact ha' p (mem_filter.mpr ⟨hp,by assumption⟩)
    · exact hb' p (mem_filter.mpr ⟨hp,by simp_all only [Bool.not_eq_true', Bool.not_eq_true]⟩)
  · refine total_paste (a := a') (b := b') (f := f) ?_ ?_
    · by_cases e : r = x
      · subst r
        simp only [a', if_true]
        exact add_charge ha.total (fun p hp he => ha.root p hp (.inr (by simpa using he)))
      · simpa only [a', if_neg e] using ha.total
    · by_cases e : r = x
      · simp only [b', if_pos e]
        exact add_charge hb.total fun p hp he => hb0 p hp (.inr he)
      · simp only [b', if_neg e]
        refine add_charge (add_charge hb.total fun p hp he => hb0 p hp (.inl he)) ?_
        intro p hp he
        have hn : p ≠ t x := fun h => hts ((congrArg v h).symm.trans he)
        exact (if_neg hn).trans (hb0 p hp (.inr he))
  · intro j z hz
    have h1 := ha.rank j z (h.free_splice f ho hne j z hz)
    have h2 := hb.rank j z (h.free_splice _ hno htne j z hz)
    have hbx := hb0 (t x) hxc (.inl rfl)
    have hby := hb0 (t y) hyc (.inr rfl)
    have hbc : B ∪ C = A := by
      ext p
      cases e : f (v p) <;> simp [B,C,e]
    rw [cost_paste]
    nth_rw 1 [← hbc]
    refine splice_cost_le hxb hyb hne hxc hyc htx hty (ha.bound x hxb) (ha.bound y hyb)
      hbx hby (fun p _ hn => by simp [a',hn]) (fun p h₁ h₂ => by simp [b',h₁,h₂]) ?_ h1 h2
    by_cases e : r = x
    · subst r
      have hax := ha.root x hxb (.inl rfl)
      have hay := ha.root y hyb (.inr (by simp))
      exact .inr (by simp [hax,hay,a',b',hne,htne,hbx])
    · exact .inl (by simp [a',b',e,htne])

#print axioms Frame.paste

end RailBridge.Ports
