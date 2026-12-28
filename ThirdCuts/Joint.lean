import ThirdCuts.Alignment
import ThirdCuts.Exchange

/-!
# Assign a single common triple

Only the three edges between the children change. The same assignment
permits both children to continue, for any two divisions of their boundaries.
-/

namespace RailBridge.ThirdCuts
open Finset
noncomputable section

variable {E : Type} [DecidableEq E] {U V X Y Z : Finset E}
    {a b : Slot → E} {m : E → Mask}

variable {P Q : Finset E}

omit [DecidableEq E] in
private theorem ready_of_aligned {u v : Packet} {i : Fin 4} {j : Slot}
    (h : Aligned (keep a b i j) (give a b i j) U V)
    (hf : Fits (keep u v i j) (give u v i j)) (σ : Equiv.Perm Row)
    (ha : ∀ k r, m (a k) r = u k (σ r)) (hb : ∀ k r, m (b k) r = v k (σ r)) :
    Ready m U V := by
  have ht : Fits (m ∘ keep a b i j) (m ∘ give a b i j) := by
    apply hf.rows σ
    · intro k r
      simp only [Function.comp_apply,keep]
      split <;> first | exact ha _ _ | exact hb _ _
    intro k r
    simp only [Function.comp_apply,give]
    split <;> first | exact ha _ _ | exact hb _ _
  rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact ⟨_,_,hp,hq,ht⟩
  exact ⟨_,_,hq,hp,ht.swap⟩

private theorem assign (ha : Places a X) (hb : Places b Y)
    (s : Fin 12) (σ : Equiv.Perm Row)
    (ha' : ∀ k r, m (a k) r = frame s false k (σ r))
    (hb' : ∀ k r, m (b k) r = frame s true k (σ r))
    (hx : X.card = 3) (hy : Y.card = 3) (hz : Z.card = 3)
    (dx : Disjoint X Z) (dy : Disjoint Y Z)
    (hl : Division U V (X ∪ Z)) (hr : Division P Q (Y ∪ Z)) :
    ∃ n : E → Mask, (∀ e ∉ Z, n e = m e) ∧ (∀ r, ∃ e ∈ Z, n e r = true) ∧
      Ready n U V ∧ Ready n P Q := by
  obtain ⟨c,i,k,d,hc,hw,hz'⟩ := position ha hb hx hy hz dx dy hl hr
  obtain ⟨g,hg,h₁,h₂⟩ := exchange s i k d
  let n (e : E) : Mask := if e ∈ Z then Function.extend c (fun j r => g j (σ r)) m e else m e
  have he (e) (h : e ∉ Z) : n e = m e := if_neg h
  have hnew (j r) : n (c j) r = g j (σ r) := by
    simp only [n,if_pos (hc.mem j),hc.inj.extend_apply]
  refine ⟨n,he,fun r => ?_,ready_of_aligned hw h₁ σ ?_ hnew,
    ready_of_aligned hz' h₂ σ ?_ hnew⟩
  · obtain ⟨j,hj⟩ := hg (σ r)
    exact ⟨c j,hc.mem j,(hnew j r).trans hj⟩
  · intro j r
    rw [he _ (disjoint_left.mp dx (ha.mem j)),ha']
  intro j r
  rw [he _ (disjoint_left.mp dy (hb.mem j)),hb']

/-- The same three new masks work for both prescribed divisions. -/
theorem joint (h : Ready m X Y) (hx : X.card = 3) (hy : Y.card = 3) (hz : Z.card = 3)
    (dx : Disjoint X Z) (dy : Disjoint Y Z)
    (hl : Division U V (X ∪ Z)) (hr : Division P Q (Y ∪ Z)) :
    ∃ n : E → Mask, (∀ e ∉ Z, n e = m e) ∧ (∀ r, ∃ e ∈ Z, n e r = true) ∧
      Ready n U V ∧ Ready n P Q := by
  obtain ⟨a,b,ha,hb,s,d,p,q,σ,h₁,h₂⟩ := h
  have hp (j r) : m ((a ∘ p.symm) j) r = frame s d j (σ r) := by
    simpa using h₁ (p.symm j) r
  have hq (j r) : m ((b ∘ q.symm) j) r = frame s (!d) j (σ r) := by
    simpa using h₂ (q.symm j) r
  cases d
  · exact assign (ha.perm p.symm) (hb.perm q.symm) s σ hp hq hx hy hz dx dy hl hr
  obtain ⟨n,he,hg,hR,hL⟩ :=
    assign (hb.perm q.symm) (ha.perm p.symm) s σ hq hp hy hx hz dy dx hr hl
  exact ⟨n,he,hg,hL,hR⟩

#print axioms joint

end
end RailBridge.ThirdCuts
