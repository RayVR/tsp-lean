import LinkPaths.TwoMixed
import LinkPaths.Align

/-!
# Match two triples for all three omissions

Two disjoint mixed pairs give the first two labels. The unused
edge of each triple receives the third label.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {A B M : Finset E} {a b u v x y : E} {p : E → Fin 3}


/-- For any two disjoint triples, select one bijection to the three
labels on each triple. After one label is omitted, the remaining
labels extend to three connected spanning classes. -/
theorem two_triples (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (ha : A.card = 3) (hb : B.card = 3) (hd : Disjoint A B) :
    ∃ c : E → Fin 3, Set.InjOn c A ∧ Set.InjOn c B ∧
      ∀ r : Fin 3, ∃ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
        ∀ e ∈ A ∪ B, c e ≠ r → q e = c e := by
  by_cases h : ∃ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      Set.InjOn q A ∧ Set.InjOn q B
  · obtain ⟨q,hq,hi,hj⟩ := h
    exact ⟨q,hi,hj,fun _ => ⟨q,hq,fun _ _ _ => rfl⟩⟩
  push_neg at h
  obtain ⟨a,ha',b,hb',x,hx,y,hy,H,J⟩ := two_mixed hp ha hb hd
  obtain ⟨u,hu,hux,hA⟩ := remaining ha ha' hx
  obtain ⟨v,hv,hvy,hB⟩ := remaining hb hb' hy
  let c (e : E) : Fin 3 := if e ∈ ({a,b} : Finset E) then 0 else
    if e ∈ ({x,y} : Finset E) then 1 else 2
  have ca : c a = 0 := by simp [c]
  have cb : c b = 0 := by simp [c]
  have cx : c x = 1 := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hx
    have ht : x ≠ b := fun h => disjoint_left.mp hd hm (h.symm ▸ hb')
    simp [c,hn,ht]
  have cy : c y = 1 := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hy
    have ht : y ≠ a := fun h => disjoint_left.mp hd (h.symm ▸ ha') hm
    simp [c,hn,ht]
  have cu : c u = 2 := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hu
    have ht := disjoint_left.mp hd hm
    have hb : u ≠ b := fun h => ht (h.symm ▸ hb')
    have hy : u ≠ y := fun h => ht (h.symm ▸ (mem_erase.mp hy).2)
    simp [c,hn,hux,hb,hy]
  have cv : c v = 2 := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hv
    have ht := disjoint_left.mp hd.symm hm
    have ha : v ≠ a := fun h => ht (h.symm ▸ ha')
    have hx : v ≠ x := fun h => ht (h.symm ▸ (mem_erase.mp hx).2)
    simp [c,hn,hvy,ha,hx]
  refine ⟨c,three_inj hA (by simp [cx,ca]) (by simp [cu,ca]) (by simp [cx,cu]),
    three_inj hB (by simp [cy,cb]) (by simp [cv,cb]) (by simp [cy,cv]),?_⟩
  intro r
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with rfl|rfl|rfl
  · have hx' := mem_erase.mpr ⟨hux,(mem_erase.mp hu).2⟩
    have hy' := mem_erase.mpr ⟨hvy,(mem_erase.mp hv).2⟩
    obtain ⟨q,hq,qx,qy,qu,qv⟩ := J.align ha hb hd (mem_erase.mp hx).2
      (mem_erase.mp hy).2 hx' hy' h (by decide : (1 : Fin 3) ≠ 2)
    refine ⟨q,hq,?_⟩
    intro e he
    simp only [hA,hB,mem_union,mem_insert,mem_singleton] at he
    rcases he with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> simp [ca,cb,cx,cy,cu,cv,qx,qy,qu,qv]
  · obtain ⟨q,hq,qa,qb,qu,qv⟩ := H.align ha hb hd ha' hb' hu hv h (by decide : (0 : Fin 3) ≠ 2)
    refine ⟨q,hq,?_⟩
    intro e he
    simp only [hA,hB,mem_union,mem_insert,mem_singleton] at he
    rcases he with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> simp [ca,cb,cx,cy,cu,cv,qa,qb,qu,qv]
  obtain ⟨q,hq,qa,qb,qx,qy⟩ := H.align ha hb hd ha' hb' hx hy h (by decide : (0 : Fin 3) ≠ 1)
  refine ⟨q,hq,?_⟩
  intro e he
  simp only [hA,hB,mem_union,mem_insert,mem_singleton] at he
  rcases he with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> simp [ca,cb,cx,cy,cu,cv,qa,qb,qx,qy]

#print axioms two_triples

/-- Add loops to complete short groups. They do not contribute
to the connectivity of a class. -/
theorem short_groups (v : V) (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (ha : A.card ≤ 3) (hb : B.card ≤ 3) (hd : Disjoint A B) :
    ∃ c : E → Fin 3, Set.InjOn c A ∧ Set.InjOn c B ∧
      ∀ r : Fin 3, ∃ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
        ∀ e ∈ A ∪ B, c e ≠ r → q e = c e := by
  let d : E ⊕ Bool × Fin 3 → V × V := Sum.elim g (fun _ => (v,v))
  let u : E ⊕ Bool × Fin 3 → Fin 3 := Sum.elim p (fun _ => 0)
  have hu : ∀ i, Connected d (univ.filter fun e => u e = i) := by
    intro i f hf
    exact hp i f (fun e he => hf (.inl e) (by simpa [u] using he))
  obtain ⟨X,_,hx⟩ := exists_subset_card_eq
    (show 3 - A.card ≤ (univ : Finset (Fin 3)).card by simp)
  obtain ⟨Y,_,hy⟩ := exists_subset_card_eq
    (show 3 - B.card ≤ (univ : Finset (Fin 3)).card by simp)
  let L := A.disjSum (X.image (fun i => (false,i)))
  let R := B.disjSum (Y.image (fun i => (true,i)))
  have hl : L.card = 3 := by
    unfold L
    rw [card_disjSum,card_image_of_injective _ (by intro m n; simp),hx]
    omega
  have hr : R.card = 3 := by
    unfold R
    rw [card_disjSum,card_image_of_injective _ (by intro m n; simp),hy]
    omega
  have hd' : Disjoint L R := by
    apply disjoint_left.mpr
    rintro (e|⟨b,i⟩)
    · simpa [L,R] using (show e ∈ A → e ∈ B → False from fun h => disjoint_left.mp hd h)
    cases b <;> simp [L,R]
  obtain ⟨c,hi,hj,h⟩ := two_triples hu hl hr hd'
  refine ⟨c ∘ Sum.inl,?_,?_,fun r => ?_⟩
  · exact fun _ he _ hf h => Sum.inl.inj
      (hi (inl_mem_disjSum.mpr he) (inl_mem_disjSum.mpr hf) h)
  · exact fun _ he _ hf h => Sum.inl.inj
      (hj (inl_mem_disjSum.mpr he) (inl_mem_disjSum.mpr hf) h)
  obtain ⟨q,hq,hc⟩ := h r
  refine ⟨q ∘ Sum.inl,?_,fun e he => hc (.inl e) (by simpa [L,R] using he)⟩
  intro i f hf
  apply hq i f
  rintro (e|e) he
  · exact hf e (by simpa using he)
  rfl

#print axioms short_groups

end
end RailBridge.Precolor
