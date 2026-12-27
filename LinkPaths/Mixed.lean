import LinkPaths.Exchange

/-!
# A change of the mixed pair

Give two marks to each of three classes. If just one class meets
both triples, another partition can change the mark from one triple.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {A B M : Finset E} {a b u v x y : E} {p : E → Fin 3}

/-- The two edges are the only marks of their color in some partition. -/
def OnlyPair (g : E → V × V) (M : Finset E) (a b : E) : Prop :=
  ∃ p : E → Fin 3, (∀ i, Connected g (univ.filter fun e => p e = i)) ∧
    p a = p b ∧ ∀ e ∈ M, p e = p a → e = a ∨ e = b

omit [DecidableEq E] in
theorem OnlyPair.flip (h : OnlyPair g M a b) : OnlyPair g M b a := by
  obtain ⟨p,hp,h,hs⟩ := h
  exact ⟨p,hp,h.symm,fun e he he' => (hs e he (he'.trans h.symm)).symm⟩

/-- Send one of two marks to a class with a single mark.
The single mark ends with one of the two. -/
private theorem single (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (h : p x ≠ p v) (hw : p v = p y) (hne : y ≠ v)
    (hs : ∀ e ∈ M, p e = p x → e = x)
    (ht : ∀ e ∈ M, p e = p v → e = v ∨ e = y) :
    OnlyPair g M x v ∨ OnlyPair g M x y := by
  obtain ⟨q,hq,hl,hr,ho⟩ := exchange hp h.symm {v}
  have hv : q v = p x := by simpa using hl v rfl
  have hy : q y = p v := by simpa [hne] using hl y hw.symm
  have H (e) (he : e ∈ M) (hne : e ≠ x) (heq : q e = q x) :
      e = v ∨ e = y := by
    by_cases ha : p e = p v
    · exact ht e he ha
    have hb : p e ≠ p x := fun h => hne (hs e he h)
    rw [ho e ha hb] at heq
    exact ((hr x rfl).elim (fun h => ha (heq.trans h)) (fun h => hb (heq.trans h))).elim
  rcases hr x rfl with he|he
  · right
    refine ⟨q,hq,he.trans hy.symm,fun e hm hq => ?_⟩
    by_cases hn : e = x
    · exact .inl hn
    exact .inr ((H e hm hn hq).resolve_left (fun hz => h (hv.symm.trans
      (hz ▸ hq : q v = q x) |>.trans he)))
  left
  refine ⟨q,hq,he.trans hv.symm,fun e hm hq => ?_⟩
  by_cases hn : e = x
  · exact .inl hn
  exact .inr ((H e hm hn hq).resolve_right (fun hz => h (he.symm.trans
    (hz ▸ hq : q y = q x).symm |>.trans hy)))

/-- The mixed pair can change its member of A.
The member of B may also change. -/
theorem change_mixed
    (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hs : p a = p b)
    {i j : Fin 3} (hi : i ≠ p a) (hj : j ≠ p a) (hn : i ≠ j)
    (ha : (A.erase a).card = 2) (hb : (B.erase b).card = 2)
    (hA : ∀ e ∈ A.erase a, p e = i) (hB : ∀ e ∈ B.erase b, p e = j)
    (hb' : b ∈ B) :
    ∃ x ∈ A.erase a, ∃ y ∈ B, OnlyPair g (A ∪ B) x y := by
  obtain ⟨u,x,hux,hU⟩ := card_eq_two.mp ha
  obtain ⟨v,y,hvy,hV⟩ := card_eq_two.mp hb
  have hu : u ∈ A.erase a := by simp [hU]
  have hx : x ∈ A.erase a := by simp [hU]
  have hv : v ∈ B.erase b := by simp [hV]
  have hy : y ∈ B.erase b := by simp [hV]
  obtain ⟨q,hq,hl,hr,ho⟩ := exchange hp hi {u}
  have hqu : q u = p a := by simpa using hl u (hA _ hu)
  have hqx : q x = i := by simpa [hux.symm] using hl x (hA _ hx)
  have hqv (e) (he : e ∈ B.erase b) : q e = j :=
    (ho e ((hB e he).trans_ne hn.symm) ((hB e he).trans_ne hj)).trans (hB e he)
  have hm : ∃ w ∈ A.erase a, q w ≠ q a := by
    by_cases hs : q u = q a
    · exact ⟨x,hx,by rw [hqx,← hs,hqu]; exact hi⟩
    exact ⟨u,hu,hs⟩
  obtain ⟨w,hw,hw'⟩ := hm
  have full (e) (he : e ∈ A.erase a) : q e = i ∨ q e = p a := by
    rw [hU,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact .inr hqu
    exact .inl hqx
  have hne : q w ≠ j := (full _ hw).elim (fun t => t.trans_ne hn) (fun t => t.trans_ne hj.symm)
  have H (e) (he : e ∈ A ∪ B) (h : q e = q w) : e = w ∨ e = b := by
    rcases mem_union.mp he with he|he
    · have hv : e ≠ a := fun ht => hw' (h.symm.trans (congrArg q ht))
      have hu' := mem_erase.mpr ⟨hv,he⟩
      left
      rw [hU,mem_insert,mem_singleton] at hu' hw
      have hux' : q u ≠ q x := by rw [hqu,hqx]; exact hi.symm
      rcases hu' with rfl|rfl <;> rcases hw with rfl|rfl <;>
        first | rfl | exact (hux' h).elim | exact (hux' h.symm).elim
    right
    by_contra hn
    exact hne (h.symm.trans (hqv _ (mem_erase.mpr ⟨hn,he⟩)))
  refine ⟨w,hw,?_⟩
  by_cases hz : q w = q b
  · exact ⟨b,hb',q,hq,hz,H⟩
  have hs' (e) (he : e ∈ A ∪ B) (h : q e = q w) : e = w :=
    (H _ he h).resolve_right (fun t => hz (h.symm.trans (congrArg q t)))
  have ht' (e) (he : e ∈ A ∪ B) (h : q e = q v) : e = v ∨ e = y := by
    rw [hqv _ hv] at h
    have other : q e = i ∨ q e = p a → False := by
      rw [h]
      exact fun hh => hh.elim hn.symm hj
    rcases mem_union.mp he with he|he
    · by_cases het : e = a
      · subst e
        exact (other (hr _ rfl)).elim
      exact (other (full _ (mem_erase.mpr ⟨het,he⟩))).elim
    by_cases het : e = b
    · subst e
      exact (other (hr _ hs.symm)).elim
    simpa only [hV,mem_insert,mem_singleton] using (mem_erase.mpr ⟨het,he⟩ : e ∈ B.erase b)
  rcases single hq (hne.trans_eq (hqv _ hv).symm) ((hqv _ hv).trans (hqv _ hy).symm)
    hvy.symm hs' ht' with h|h
  · exact ⟨v,(mem_erase.mp hv).2,h⟩
  exact ⟨y,(mem_erase.mp hy).2,h⟩

#print axioms change_mixed

end
end RailBridge.Precolor
