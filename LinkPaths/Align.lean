import LinkPaths.Mixed

/-!
# Align another pair with different colors

Keep the color with one mixed pair. Two exchanges on the other
colors suffice unless each triple already uses all three colors.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {A B M : Finset E} {a b u v x y : E} {p : E → Fin 3}


omit [Fintype E] in
theorem remaining (ha : A.card = 3) (ha' : a ∈ A) (hx : x ∈ A.erase a) :
    ∃ u ∈ A.erase a, u ≠ x ∧ A = {a,x,u} := by
  obtain ⟨u,hu⟩ := card_eq_one.mp (show ((A.erase a).erase x).card = 1 by
    rw [card_erase_of_mem hx,card_erase_of_mem ha',ha])
  obtain ⟨hn,h⟩ := mem_erase.mp (show u ∈ (A.erase a).erase x from hu.symm ▸ mem_singleton_self _)
  exact ⟨u,h,hn,by rw [← hu,insert_erase hx,insert_erase ha']⟩

omit [Fintype E] in
theorem three_inj {I : Type} {c : E → I} (ha : A = {a,x,u})
    (hx : c x ≠ c a) (hu : c u ≠ c a) (hne : c x ≠ c u) : Set.InjOn c A := by
  have hn : a ∉ ({x,u} : Set E) := by
    rintro (rfl|h)
    · exact hx rfl
    exact hu (congrArg c (Set.mem_singleton_iff.mp h).symm)
  rw [ha,coe_insert,coe_insert,coe_singleton,Set.injOn_insert hn]
  exact ⟨Set.injOn_pair.mpr (fun h => (hne h).elim),by simp [hx,hu]⟩

/-- Separate x from u unless x already has the color of y. -/
private theorem first_move (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (he : p a = p b) (hx : p x ≠ p a) (hu : p u ≠ p a)
    (hy : p y ≠ p a) (hv : p v ≠ p a) (hxu : x ≠ u) :
    ∃ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      q a = q b ∧ q x ≠ q a ∧ q u ≠ q a ∧ q y ≠ q a ∧ q v ≠ q a ∧
      (q x = q y ∨ q x ≠ q u) := by
  by_cases h : p x = p y ∨ p x ≠ p u
  · exact ⟨p,hp,he,hx,hu,hy,hv,h⟩
  push_neg at h
  obtain ⟨q,hq,hl,hr,ho⟩ := exchange hp h.1 {u}
  have qa := ho a hx.symm hy.symm
  have qb := ho b (he.symm.trans_ne hx.symm) (he.symm.trans_ne hy.symm)
  have qx : q x = p x := by simpa [hxu] using hl x rfl
  have qu : q u = p y := by simpa using hl u h.2.symm
  have other (z) (hz : p z ≠ p a) : q z ≠ q a := by
    rw [qa]
    by_cases h₁ : p z = p x
    · rw [hl _ h₁]
      split <;> assumption
    by_cases h₂ : p z = p y
    · exact (hr _ h₂).elim (fun h' => h'.trans_ne hx) (fun h' => h'.trans_ne hy)
    rw [ho _ h₁ h₂]
    exact hz
  exact ⟨q,hq,qa.trans (he.trans qb.symm),other x hx,other u hu,other y hy,other v hv,
    .inr (by rw [qx,qu]; exact h.1)⟩

/-- Keep the mixed pair. Either another specified pair has one color
or all three colors occur in each triple. -/
private theorem second_move (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (he : p a = p b) (hx : p x ≠ p a) (hu : p u ≠ p a)
    (hy : p y ≠ p a) (hv : p v ≠ p a) (huv : u ≠ v) (hyv : y ≠ v)
    (h : p x = p y ∨ p x ≠ p u) :
    ∃ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      q a = q b ∧ q x ≠ q a ∧ q u ≠ q a ∧ q y ≠ q a ∧ q v ≠ q a ∧
      (q x = q y ∨ q x ≠ q u ∧ q y ≠ q v) := by
  by_cases hn : p x = p y ∨ p x ≠ p u ∧ p y ≠ p v
  · exact ⟨p,hp,he,hx,hu,hy,hv,hn⟩
  push_neg at hn
  have pyv := hn.2 (h.resolve_left hn.1)
  have pu : p u = p y := by
    have := h.resolve_left hn.1
    omega
  obtain ⟨q,hq,hl,hr,ho⟩ := exchange hp hn.1.symm {v}
  have qa := ho a hy.symm hx.symm
  have qb := ho b (he.symm.trans_ne hy.symm) (he.symm.trans_ne hx.symm)
  have qu : q u = p y := by simpa [huv] using hl u pu
  have qy : q y = p y := by simpa [hyv] using hl y rfl
  have qv : q v = p x := by simpa using hl v pyv.symm
  refine ⟨q,hq,qa.trans (he.trans qb.symm),?_,qu.trans_ne (hy.trans_eq qa.symm),
    qy.trans_ne (hy.trans_eq qa.symm),qv.trans_ne (hx.trans_eq qa.symm),?_⟩
  · rw [qa]
    exact (hr _ rfl).elim (fun t => t.trans_ne hy) (fun t => t.trans_ne hx)
  rw [qu,qy,qv]
  rcases hr _ rfl with h'|h'
  · exact .inl h'
  exact .inr ⟨h'.trans_ne hn.1,hn.1.symm⟩

/-- A mixed pair and any disjoint mixed pair can occupy two specified
classes, unless a single partition already separates the two triples. -/
theorem OnlyPair.align (H : OnlyPair g (A ∪ B) a b)
    (ha : A.card = 3) (hb : B.card = 3) (hd : Disjoint A B)
    (ha' : a ∈ A) (hb' : b ∈ B) (hx : x ∈ A.erase a) (hy : y ∈ B.erase b)
    (hn : ∀ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) →
      Set.InjOn q A → Set.InjOn q B → False)
    {s t : Fin 3} (hst : s ≠ t) :
    ∃ q : E → Fin 3, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      q a = s ∧ q b = s ∧ q x = t ∧ q y = t := by
  obtain ⟨u,hu,hux,hA⟩ := remaining ha ha' hx
  obtain ⟨v,hv,hvy,hB⟩ := remaining hb hb' hy
  obtain ⟨p,hp,he,hh⟩ := H
  have h₁ (z) (hz : z ∈ A.erase a) : p z ≠ p a := by
    obtain ⟨hi,hj⟩ := mem_erase.mp hz
    intro t
    obtain rfl := (hh z (mem_union_left _ hj) t).resolve_left hi
    exact disjoint_left.mp hd hj hb'
  have h₂ (z) (hz : z ∈ B.erase b) : p z ≠ p a := by
    obtain ⟨hi,hj⟩ := mem_erase.mp hz
    intro t
    obtain rfl := (hh z (mem_union_right _ hj) t).resolve_right hi
    exact disjoint_left.mp hd ha' hj
  obtain ⟨q,hq,he',qx,qu,qy,qv,h⟩ :=
    first_move hp he (h₁ x hx) (h₁ u hu) (h₂ y hy) (h₂ v hv) hux.symm
  have huv : u ≠ v := fun t => disjoint_left.mp hd (mem_erase.mp hu).2 (t.symm ▸ (mem_erase.mp hv).2)
  obtain ⟨w,hw,he'',wx,wu,wy,wv,ht⟩ := second_move hq he' qx qu qy qv huv hvy.symm h
  have hxy : w x = w y := ht.resolve_right fun h' =>
    hn w hw (three_inj hA wx wu h'.1) (three_inj hB (wy.trans_eq he'') (wv.trans_eq he'') h'.2)
  let π := Equiv.swap (w a) s
  let τ := π.trans (Equiv.swap (π (w x)) t)
  have heq : π (w a) = s := Equiv.swap_apply_left _ _
  have hne : s ≠ π (w x) := heq.symm.trans_ne (π.injective.ne wx.symm)
  refine ⟨τ ∘ w,?_,?_⟩
  · intro i
    convert hw (τ.symm i) using 1
    ext e
    simp [Equiv.eq_symm_apply]
  have ht : τ (w a) = s := by
    change Equiv.swap (π (w x)) t (π (w a)) = s
    rw [heq,Equiv.swap_apply_of_ne_of_ne hne hst]
  have hτ : τ (w x) = t := Equiv.swap_apply_left _ _
  simp only [Function.comp_apply,← he'',← hxy,ht,hτ,and_self]

#print axioms OnlyPair.align

end
end RailBridge.Precolor
