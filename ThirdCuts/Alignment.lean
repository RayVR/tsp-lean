import ThirdCuts.Division

/-!
# The two divisions below a pair of children

A set of three old contacts and three new contacts has a division into two triples.
Up to exchange of the triples, each division either preserves both sets or swaps
one old and one new contact. The two children can mark the same new contact.
-/

namespace RailBridge.ThirdCuts
open Finset
noncomputable section

variable {E : Type} [DecidableEq E] {U V X Y Z : Finset E}
    {a b : Slot → E} {m : E → Mask}

private def Marked (x z : Slot → Bool) (i : Fin 4) (j : Slot) (o : Bool) : Prop :=
  ∀ k, x k = (if k.val = i.val then !o else o) ∧
    z k = (if i.val < 3 ∧ k = j then o else !o)

private theorem mark (x z : Slot → Bool)
    (h : (∑ k, (x k).toNat) + (∑ k, (z k).toNat) = 3) :
    ∃ i j o, Marked x z i j o := by
  have test : ∀ (a b c d e f : Bool),
      a.toNat + b.toNat + c.toNat + (d.toNat + e.toNat + f.toNat) = 3 →
      ∃ i j o, Marked ![a,b,c] ![d,e,f] i j o := by
    unfold Marked
    decide +kernel
  simp only [Fin.sum_univ_three] at h
  have hx : ![x 0,x 1,x 2] = x := by funext k; fin_cases k <;> rfl
  have hz : ![z 0,z 1,z 2] = z := by funext k; fin_cases k <;> rfl
  simpa only [hx,hz] using test (x 0) (x 1) (x 2) (z 0) (z 1) (z 2) h

private theorem Marked.perm {x z : Slot → Bool} {i : Fin 4} {j l : Slot} {o : Bool}
    (h : Marked x z i j o) (p : Equiv.Perm Slot) (hp : i.val < 3 → p l = j) :
    Marked x (z ∘ p) i l o := by
  intro k
  refine ⟨(h k).1,?_⟩
  change z (p k) = _
  rw [(h (p k)).2]
  by_cases hi : i.val < 3
  · simp only [← hp hi,p.injective.eq_iff]
  simp [hi]

private theorem orders (i k : Fin 4) (a b : Slot) :
    ∃ (d : Bool) (p : Equiv.Perm Slot),
      (i.val < 3 → p 0 = a) ∧ (k.val < 3 → p (other i k d) = b) := by
  by_cases hi : i.val < 3
  · by_cases hk : k.val < 3
    · by_cases hab : a = b
      · subst b
        exact ⟨false,Equiv.swap 0 a,fun _ => Equiv.swap_apply_left _ _,
          fun _ => by simp [other]⟩
      let q := Equiv.swap (0 : Slot) a
      have hn : q.symm b ≠ 0 := by
        intro he
        have h : q 0 = a := Equiv.swap_apply_left _ _
        exact hab (h.symm.trans (by rw [← he,q.apply_symm_apply]))
      exact ⟨true,(Equiv.swap 1 (q.symm b)).trans q,
        fun _ => by
          rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Slot) ≠ 1) hn.symm]
          exact Equiv.swap_apply_left _ _,
        fun _ => by simp [other,hi,hk]⟩
    exact ⟨false,Equiv.swap 0 a,fun _ => Equiv.swap_apply_left _ _,fun h => (hk h).elim⟩
  exact ⟨false,Equiv.swap 0 b,fun h => (hi h).elim,fun _ => by simp [other]⟩

omit [DecidableEq E] in
private theorem keep_inj (ha : Places a X) (hb : Places b Z) (hd : Disjoint X Z)
    (i : Fin 4) (j : Slot) : Function.Injective (keep a b i j) := by
  intro p q he
  unfold keep at he
  split_ifs at he with hp hq hq
  · exact Fin.ext (hp.trans hq.symm)
  · exact (disjoint_left.mp hd (ha.mem q) (he ▸ hb.mem j)).elim
  · exact (disjoint_left.mp hd (ha.mem p) (he.symm ▸ hb.mem j)).elim
  exact ha.inj he

omit [DecidableEq E] in
private theorem give_inj (ha : Places a X) (hb : Places b Z) (hd : Disjoint X Z)
    (i : Fin 4) (j : Slot) : Function.Injective (give a b i j) := by
  intro p q he
  unfold give at he
  split_ifs at he with hp hq hq
  · exact hp.2.trans hq.2.symm
  · exact (disjoint_left.mp hd (ha.mem _) (he.symm ▸ hb.mem q)).elim
  · exact (disjoint_left.mp hd (ha.mem _) (he ▸ hb.mem p)).elim
  exact hb.inj he

private def side (U : Finset E) (e : E) : Bool := decide (e ∈ U)

private theorem choose_mark (ha : Places a X) (hb : Places b Z)
    (h : Division X Z (X ∪ Z)) (t : Division U V (X ∪ Z)) :
    ∃ i j o, Marked (side U ∘ a) (side U ∘ b) i j o := by
  apply mark
  have ht : U ⊆ X ∪ Z := by rw [← t.cover]; exact subset_union_left
  have hh : ∑ e ∈ X ∪ Z, (side U e).toNat = 3 := by
    have hh (e : E) : (side U e).toNat = if e ∈ U then 1 else 0 := by
      by_cases he : e ∈ U <;> simp [side,he]
    simp only [hh,sum_boole,filter_mem_eq_inter,
      inter_eq_right.mpr ht,t.left,Nat.cast_id]
  rwa [sum_union h.separate,ha.total h.left,hb.total h.right] at hh

def Aligned (a b : Slot → E) (U V : Finset E) : Prop :=
  (Places a U ∧ Places b V) ∨ (Places a V ∧ Places b U)

private theorem aligned (ha : Places a X) (hb : Places b Z) (hd : Disjoint X Z)
    (t : Division U V (X ∪ Z)) {i : Fin 4} {j : Slot} {o : Bool}
    (hc : Marked (side U ∘ a) (side U ∘ b) i j o) :
    Aligned (keep a b i j) (give a b i j) U V := by
  have hx (k) : keep a b i j k ∈ U ∪ V := by
    rw [t.cover]
    unfold keep
    split
    · exact mem_union_right _ (hb.mem _)
    exact mem_union_left _ (ha.mem _)
  have hy (k) : give a b i j k ∈ U ∪ V := by
    rw [t.cover]
    unfold give
    split
    · exact mem_union_left _ (ha.mem _)
    exact mem_union_right _ (hb.mem _)
  have hm (k) : side U (a k) = if k.val = i.val then !o else o := (hc k).1
  have hn (k) : side U (b k) = if i.val < 3 ∧ k = j then o else !o := (hc k).2
  have hk (k) : side U (keep a b i j k) = o := by
    unfold keep
    split <;> rename_i he
    · rw [hn,if_pos ⟨he ▸ k.isLt,rfl⟩]
    rw [hm,if_neg he]
  have hg (k) : side U (give a b i j k) = !o := by
    unfold give
    split <;> rename_i he
    · rw [hm,if_pos (Nat.mod_eq_of_lt he.1)]
    rw [hn,if_neg he]
  have hi := keep_inj ha hb hd i j
  have hj := give_inj ha hb hd i j
  cases o
  · refine Or.inr ⟨⟨hi,fun k => ?_⟩,⟨hj,fun k => ?_⟩⟩
    · exact (mem_union.mp (hx k)).resolve_left (by simpa [side] using hk k)
    simpa [side] using hg k
  refine Or.inl ⟨⟨hi,fun k => ?_⟩,⟨hj,fun k => ?_⟩⟩
  · simpa [side] using hk k
  exact (mem_union.mp (hy k)).resolve_left (by simpa [side] using hg k)

variable {P Q : Finset E}

/-- The two divisions give indices for a single entry in the table. -/
theorem position (ha : Places a X) (hb : Places b Y) (hx : X.card = 3) (hy : Y.card = 3)
    (hz : Z.card = 3) (dx : Disjoint X Z) (dy : Disjoint Y Z)
    (hl : Division U V (X ∪ Z)) (hr : Division P Q (Y ∪ Z)) :
    ∃ (c : Slot → E) (i k : Fin 4) (d : Bool), Places c Z ∧
      Aligned (keep a c i 0) (give a c i 0) U V ∧
      Aligned (keep b c k (other i k d)) (give b c k (other i k d)) P Q := by
  obtain ⟨c,hc⟩ := places hz
  obtain ⟨i,j,o,h₁⟩ := choose_mark ha hc ⟨hx,hz,dx,rfl⟩ hl
  obtain ⟨k,l,t,h₂⟩ := choose_mark hb hc ⟨hy,hz,dy,rfl⟩ hr
  obtain ⟨d,p,hp,hq⟩ := orders i k j l
  exact ⟨c ∘ p,i,k,d,hc.perm p,aligned ha (hc.perm p) dx hl (h₁.perm p hp),
    aligned hb (hc.perm p) dy hr (h₂.perm p hq)⟩

end
end RailBridge.ThirdCuts
