import FactorContacts.Merge

/-!
# Contacts at a vertex with several neighbors in the large parts

Each two edges to different groups give a common label.
An edge contributes to as many common rows as there are other groups.
Each row counts at most twice.
-/

namespace RailBridge.FactorSwap
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {L : Finset V} {l : Duo → V → Finset V}
    {f : V → Finset V} {R : Finset (Finset V)} {t : ℕ}

def partner (a : Fin 4) (i : Duo) : Fin 4 :=
  if h : ∃ b ∈ i.val, a ≠ b then h.choose else a

theorem partner_mem {a : Fin 4} {i : Duo} (ha : a ∈ i.val) :
    partner a i ∈ i.val ∧ a ≠ partner a i := by
  have h : ∃ b ∈ i.val, a ≠ b := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (i.val.erase a).card by
      rw [card_erase_of_mem ha,duo_size]; decide)
    exact ⟨b,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm⟩
  rw [partner,dif_pos h]
  exact h.choose_spec

@[simp] theorem partner_duo {a b : Fin 4} (h : a ≠ b) :
    partner a (duo a b h) = b := by
  obtain ⟨hu,hn⟩ := partner_mem (a := a) (i := duo a b h) (by simp [duo])
  exact mem_singleton.mp ((mem_insert.mp hu).resolve_left hn.symm)

theorem partner_inj (a : Fin 4) (I : Finset Duo) :
    Set.InjOn (partner a) ↑(I.filter fun i => a ∈ i.val) := by
  intro i hi j hj h
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  obtain ⟨hb,hn⟩ := partner_mem hi'
  exact (duo_eq hn hi' hb).trans (duo_eq hn hj' (h.symm ▸ (partner_mem hj').1)).symm

theorem Separated.pair (hs : Separated L l t f) {a b : Finset V}
    {I : Finset Duo} (hI : t ≤ 2 * I.card) (hn : I.Nonempty)
    (hc : ∀ i ∈ I, ∃ u ∈ L, ∃ v ∈ L, f u = a ∧ f v = b ∧ l i u = l i v) :
    a = b := by
  by_contra hab
  obtain ⟨i,hi⟩ := hn
  obtain ⟨u,hu,v,hv,ha,hb,_⟩ := hc i hi
  have hr : ({a,b} : Finset (Finset V)) ⊆ L.image f :=
    insert_subset (mem_image.mpr ⟨u,hu,ha⟩) (singleton_subset_iff.mpr
      (mem_image.mpr ⟨v,hv,hb⟩))
  have hc2 : ({a,b} : Finset (Finset V)).card = 2 := by simp [hab]
  have hw := hs _ hr (by omega)
  rw [hc2,show 2 - 1 = 1 by decide,mul_one] at hw
  have hi' : I ⊆ sharedRows L l f {a,b} := by
    intro j hj
    obtain ⟨x,hx,y,hy,he,he',heq⟩ := hc j hj
    exact mem_filter.mpr ⟨mem_univ _,x,hx,y,hy,by simp [he],by simp [he'],
      by rwa [he,he'],heq⟩
  have := card_le_card hi'
  omega

variable {E : Type} {P : Finset E} {k : E → Fin 4} {w : E → V}

private theorem arm_count (hk : Set.InjOn k ↑P) (hw : ∀ e ∈ P, w e ∈ L)
    (hc : ∀ i : Duo, ∀ e ∈ P, ∀ d ∈ P, k e ∈ i.val → k d ∈ i.val → l i (w e) = l i (w d))
    (e : E) (he : e ∈ P) (f : V → Finset V) :
    (P.image (f ∘ w)).card - 1 ≤
      ((sharedRows L l f (P.image (f ∘ w))).filter fun i => k e ∈ i.val).card := by
  let Q := P.filter fun d => f (w e) ≠ f (w d)
  let R := P.image (f ∘ w)
  let I := (sharedRows L l f R).filter fun i => k e ∈ i.val
  have hr : R.erase (f (w e)) ⊆ Q.image (f ∘ w) := by
    intro a ha
    obtain ⟨hn,ha⟩ := mem_erase.mp ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,hn.symm⟩,rfl⟩
  have hh : Q.image k ⊆ I.image (partner (k e)) := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    obtain ⟨hd,hn⟩ := mem_filter.mp hd
    have hn' : k e ≠ k d := fun h => hn (congrArg (f ∘ w) (hk he hd h))
    let i := duo (k e) (k d) hn'
    have he' : k e ∈ i.val := by simp [i,duo]
    have hd' : k d ∈ i.val := by simp [i,duo]
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      w e,hw _ he,w d,hw _ hd,mem_image_of_mem (f ∘ w) he,mem_image_of_mem (f ∘ w) hd,
      hn,hc i _ he _ hd he' hd'⟩,he'⟩,partner_duo hn'⟩
  have he' : f (w e) ∈ R := mem_image_of_mem (f ∘ w) he
  have hk' : (Q.image k).card = Q.card := card_image_iff.mpr
    (hk.mono (fun _ h => (mem_filter.mp h).1))
  exact (card_erase_of_mem he').symm.le.trans ((card_le_card hr).trans
    (card_image_le.trans (hk'.symm.le.trans ((card_le_card hh).trans card_image_le))))

theorem Separated.arms (hs : Separated L l t f) (ht : t ≤ P.card)
    (hk : Set.InjOn k ↑P) (hw : ∀ e ∈ P, w e ∈ L)
    (hc : ∀ i : Duo, ∀ e ∈ P, ∀ d ∈ P, k e ∈ i.val → k d ∈ i.val → l i (w e) = l i (w d))
    {e d : E} (he : e ∈ P) (hd : d ∈ P) : f (w e) = f (w d) := by
  let R := P.image (f ∘ w)
  let I := sharedRows L l f R
  by_contra hn
  have hr : R ⊆ L.image f := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem f (hw _ hu)
  have hr' : 1 < R.card := one_lt_card.mpr
    ⟨_,mem_image_of_mem (f ∘ w) he,_,mem_image_of_mem (f ∘ w) hd,hn⟩
  have hu : P.card * (R.card - 1) ≤ I.card * 2 := by
    calc
      _ = ∑ _e ∈ P, (R.card - 1) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ a ∈ P, (I.filter fun i => k a ∈ i.val).card :=
        sum_le_sum fun a ha => arm_count hk hw hc a ha f
      _ = ∑ i ∈ I, (P.filter fun a => k a ∈ i.val).card := by
        simp only [card_filter]; rw [sum_comm]
      _ ≤ ∑ _i ∈ I, 2 := by
        refine sum_le_sum fun i _ => ?_
        apply le_trans _ (duo_size i).le
        exact card_le_card_of_injOn k (fun _ h => (mem_filter.mp h).2)
          (hk.mono (fun _ h => (mem_filter.mp h).1))
      _ = _ := by rw [sum_const,smul_eq_mul]
  have hl : 2 * I.card < t * (R.card - 1) := hs _ hr hr'
  rw [mul_comm I.card] at hu
  exact (not_le.mpr hl) ((Nat.mul_le_mul_right _ ht).trans hu)

end
end RailBridge.FactorSwap
