import Graft.Correction

/-!
# Use the other side's contacts in two rows

The first row on each side has its own two crossing contacts.
The third row uses the two pairs, even if they coincide.
-/

namespace Graft.Layout
open Finset Spine RailBridge
open scoped Classical
noncomputable section

variable {I E : Type} [LinearOrder I] {D : Layout I E} {s : Bool} {X : Finset E}

variable [DecidableEq E] {Y F J : Finset E} {P : Equiv.Perm E}

/-- Red and blue have different primary rows. The last row uses the two colors. -/
def primary (s : Bool) : Fin 3 := if s then 1 else 0

structure Repair (D : Layout I E) (s : Bool) (X Y : Finset E) (P : Equiv.Perm E)
    (F J : Finset E) : Prop where
  first : D.Pick s X
  other : D.Pick (!s) Y
  along : D.Along P
  spare : D.Spare s X P
  subF : F ⊆ D.internalSet s X
  subJ : J ⊆ D.internalSet s X
  ports : ∀ v, (∃ e ∈ D.internalSet s X, D.a (P e) = v) →
    (∑ e ∈ F, D.test (hit v) (P e)) + ∑ e ∈ Y, D.test (hit v) e = 1
  blocks : ∀ i, D.side i = s →
    (∑ e ∈ J, D.test (onBlocks (mark i)) e) =
    (∑ e ∈ F, D.test (onBlocks (mark i)) (P e)) + ∑ e ∈ Y, D.test (onBlocks (mark i)) e

omit [DecidableEq E] in
theorem repair [Fintype I] (hx : D.Pick s X) (hy : D.Pick (!s) Y) (ha : D.Along P)
    (hp : D.Spare s X P) : ∃ F J, D.Repair s X Y P F J := by
  obtain ⟨F,hf,hp'⟩ := D.adjust_ports s X Y P
  obtain ⟨J,hj,hb⟩ := hx.adjust_blocks hy ha hf
  exact ⟨F,J,hx,hy,ha,hp,hf,hj,hp',hb⟩

def rowA (s : Bool) (X J : Finset E) (r : Fin 3) (e : E) : ℕ :=
  if e ∉ X then 0 else if r = primary s then 1
  else if e ∈ J then (if r = primary (!s) then 1 else 0)
  else if r = 2 then 1 else 0

def rowB (s : Bool) (T F J : Finset E) (r : Fin 3) (e : E) : ℕ :=
  if e ∉ T ∨ r = primary s then 0 else if e ∈ F then 1
  else if e ∈ J then (if r = 2 then 2 else 0)
  else if r = primary (!s) then 2 else 0

def use (D : Layout I E) (s : Bool) (X : Finset E) (P : Equiv.Perm E)
    (F J : Finset E) (r : Fin 3) (e : E) : ℕ :=
  rowA s X J r e + rowB s (D.internalSet s X) F J r (P.symm e)

lemma rowA_sum (s : Bool) (X J : Finset E) (e : E) :
    ∑ r, rowA s X J r e = if e ∈ X then 2 else 0 := by
  rw [Fin.sum_univ_three]
  cases s <;> by_cases h : e ∈ X <;> by_cases g : e ∈ J <;> simp [rowA,primary,h,g]

lemma rowB_sum (s : Bool) (T F J : Finset E) (e : E) :
    ∑ r, rowB s T F J r e = if e ∈ T then 2 else 0 := by
  rw [Fin.sum_univ_three]
  cases s <;> by_cases h : e ∈ T <;> by_cases g : e ∈ J <;> by_cases k : e ∈ F <;>
    simp [rowB,primary,h,g,k]

theorem use_sum (D : Layout I E) (s : Bool) (X : Finset E) (P : Equiv.Perm E)
    (F J : Finset E) (e : E) :
    ∑ r, D.use s X P F J r e =
      (if e ∈ X then 2 else 0) + (if P.symm e ∈ D.internalSet s X then 2 else 0) := by
  simp only [use,sum_add_distrib,rowA_sum,rowB_sum]

theorem use_primary (D : Layout I E) (s : Bool) (X : Finset E) (P : Equiv.Perm E)
    (F J : Finset E) (e : E) :
    D.use s X P F J (primary s) e = if e ∈ X then 1 else 0 := by
  by_cases h : e ∈ X <;> simp [use,rowA,rowB,h]

theorem Pick.use_connected [Fintype I] (hx : D.Pick s X) (ha : D.Along P)
    (F J : Finset E) (r : Fin 3) (f : I → Bool)
    (hf : ∀ e, 0 < D.use s X P F J r e → f (D.a e).1 = f (D.b e).1)
    (i j) (hi : D.side i = s) (hj : D.side j = s) : f i = f j := by
  refine hx.connected ha f ?_ i j hi hj
  intro e he hside
  have hmem : e ∈ D.internalSet s X := mem_filter.mpr ⟨he,hside⟩
  have hs : 0 < rowA s X J r e + rowB s (D.internalSet s X) F J r e := by
    cases s <;> fin_cases r <;> simp [rowA,rowB,primary,he,hmem] <;> split_ifs <;> decide
  by_cases hn : 0 < rowA s X J r e
  · exact Or.inl (hf e (by unfold use; omega))
  right
  apply hf
  rw [use,Equiv.symm_apply_apply]
  omega

theorem Repair.crosses (h : D.Repair s X Y P F J) {r : Fin 3}
    (hr : r = primary s ∨ r = 2) :
    ∃ e, D.side (D.a e).1 ≠ D.side (D.b e).1 ∧ 0 < D.use s X P F J r e := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [h.first.cross true]; decide)
  obtain ⟨hx,hc⟩ := mem_filter.mp he
  have hd : D.side (D.a e).1 ≠ D.side (D.b e).1 := by
    rcases hc with ⟨ha,_,hb⟩|⟨hb,_,ha⟩
    · exact fun eq => hb (eq.symm.trans ha)
    · exact fun eq => ha (eq.trans hb)
  have hn : e ∉ J := fun hj => by
    have he := (mem_filter.mp (h.subJ hj)).2
    exact hd (he.1.trans he.2.symm)
  refine ⟨e,hd,?_⟩
  have hp : 0 < rowA s X J r e := by
    rcases hr with rfl|rfl <;> cases s <;> simp [rowA,primary,hx,hn]
  unfold use
  omega

variable [Fintype E]

def value (D : Layout I E) (w : E → ℕ) (f : I × Bool → ZMod 2) :=
  ∑ e, (w e : ZMod 2) * D.test f e

omit [DecidableEq E] in
theorem value_add (D : Layout I E) (w u : E → ℕ) (f : I × Bool → ZMod 2) :
    D.value (w + u) f = D.value w f + D.value u f := by
  simp [value,add_mul,sum_add_distrib]

lemma value_primary (D : Layout I E) (s : Bool) (X : Finset E) (P : Equiv.Perm E)
    (F J : Finset E) (f : I × Bool → ZMod 2) :
    D.value (D.use s X P F J (primary s)) f = ∑ e ∈ X, D.test f e := by
  simp [value,use_primary,ite_mul,← sum_filter]

lemma Repair.secondary (h : D.Repair s X Y P F J) (f : I × Bool → ZMod 2) :
    D.value (D.use s X P F J (primary (!s))) f =
      (∑ e ∈ J, D.test f e) + ∑ e ∈ F, D.test f (P e) := by
  have hz : (2 : ZMod 2) = 0 := by decide
  have ha (e : E) : (rowA s X J (primary (!s)) e : ZMod 2) =
      if e ∈ J then 1 else 0 := by
    by_cases hj : e ∈ J
    · have hx := (mem_filter.mp (h.subJ hj)).1
      cases s <;> simp [rowA,hj,hx,primary]
    cases s <;> simp [rowA,primary,hj]
  have hb (e : E) : (rowB s (D.internalSet s X) F J (primary (!s)) e : ZMod 2) =
      if e ∈ F then 1 else 0 := by
    by_cases hf : e ∈ F
    · have hx := h.subF hf
      cases s <;> simp [rowB,hf,hx,primary]
    cases s <;> simp [rowB,primary,hf,hz]
  simp only [value,use,Nat.cast_add,add_mul,sum_add_distrib,ha,hb]
  congr 1
  · simp [ite_mul,← sum_filter]
  · rw [← Equiv.sum_comp P (fun e => (if P.symm e ∈ F then (1 : ZMod 2) else 0) * D.test f e)]
    simp [ite_mul,← sum_filter]

theorem Repair.local_only (h : D.Repair s X Y P F J) (f : I × Bool → ZMod 2)
    (hf : ∀ i : I × Bool, D.side i.1 = s → f i = 0) :
    D.value (D.use s X P F J (primary (!s))) f = 0 := by
  have hz (e : E) (he : D.inside s e) : D.test f e = 0 := by
    rw [test,hf _ he.1,hf _ he.2,zero_add]
  rw [h.secondary, sum_eq_zero (fun e he => hz e (mem_filter.mp (h.subJ he)).2),
    sum_eq_zero (fun e he => hz _ (h.along.inside (mem_filter.mp (h.subF he)).2)),zero_add]

end
end Graft.Layout
