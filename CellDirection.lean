import ArcNeighbors
import DirtyRows
import GuardPaths

/-!
# Information from a clean block

Each clean block gives one truth value.
One active occurrence sends an arc to each clause with clean neighbors.
-/

namespace XorTour
open XorExpansion Node Finset

variable {n : ℕ} {P : Ports n} {b : Eqn n → Bool}
    {D : Finset (Node n)} {R : Node n → Node n → Prop}
    (ha : ∀ u v, R u v → Arc P b u v)
    (ho : ∀ u ∉ D, ∃! v, R u v) (hi : ∀ v ∉ D, ∃! u, R u v)
    (hne : ∀ u ∉ D, ∀ v ∉ D, R u v → ¬ R v u)

include ha ho hi hne

private theorem neighbors {v : Block n} (h : CleanBlock D v) (k : Fin 17) :
    (R (prev v k) (guardNode v k) ∧ R (guardNode v k) (post v k)) ∨
    (R (guardNode v k) (prev v k) ∧ R (post v k) (guardNode v k)) := by
  refine guard_orientation ha ho hi hne v k ?_ ?_ (h.2.1 k)
  · rcases prev_kind v k with ht|⟨j,_,hj⟩
    · rw [ht]; exact h.1 _
    · rw [hj]; exact h.2.2.2 _
  · rcases post_kind v k with ht|⟨j,_,hj⟩
    · rw [ht]; exact h.1 _
    · rw [hj]; exact h.2.2.1 _

omit hne in
private theorem same_orientation {v : Block n} (h : CleanBlock D v) (j : Fin 16) :
    R (guardNode v j.castSucc) (left (v,j)) ↔ R (right (v,j)) (guardNode v j.succ) := by
  have hl := h.2.2.1 j
  have hr := h.2.2.2 j
  constructor
  · intro hg
    obtain ⟨u,hu,_⟩ := ho _ hr
    rcases from_right (ha _ _ hu) with rfl|rfl
    · exact hu
    · cases (hi _ hl).unique hu hg
  · intro hg
    obtain ⟨u,hu,_⟩ := hi _ hl
    rcases into_left (ha _ _ hu) with rfl|rfl
    · exact hu
    · cases (ho _ hr).unique hu hg

private theorem guard_equal {v : Block n} (h : CleanBlock D v) (k : Fin 17) :
    R (prev v k) (guardNode v k) ↔ R (guardNode v k) (post v k) := by
  rcases neighbors ha ho hi hne h k with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact iff_of_true hl hr
  · exact iff_of_false (fun h' => prev_ne_post v k ((hi _ (h.2.1 k)).unique h' hr))
      (fun h' => prev_ne_post v k ((ho _ (h.2.1 k)).unique hl h'))

/-- All guards of a clean block have the direction of the first guard. -/
theorem read_direction {v : Block n} (h : CleanBlock D v) (k : Fin 17) :
    sense R v = true ↔ R (prev v k) (guardNode v k) := by
  induction k using Fin.induction with
  | zero => simp [sense]
  | succ j ih =>
    rw [ih,guard_equal ha ho hi hne h,post_cast,prev_succ]
    exact same_orientation ha ho hi h j

theorem clause_arc {w : Cell n} {q : Clause n} (hc : CleanBlock D w.1)
    (hat : Attach P b w q) : sense R w.1 = true ↔ R (left w) (clause q) := by
  rcases w with ⟨v,j⟩
  change CleanBlock D v at hc
  change sense R v = true ↔ _
  rw [read_direction ha ho hi hne hc j.castSucc,guard_equal ha ho hi hne hc,post_cast]
  constructor
  · intro hg
    obtain ⟨u,hu,_⟩ := ho _ (hc.2.2.1 j)
    rcases from_left (ha _ _ hu) with rfl|⟨_,hn⟩|⟨t,rfl,ht⟩
    · exact (hne _ (hc.2.1 _) _ (hc.2.2.1 _) hg hu).elim
    · exact (hn ⟨q,hat⟩).elim
    · rwa [unique_attach P b ht hat] at hu
  · intro hq
    have h := neighbors ha ho hi hne hc j.castSucc
    rw [post_cast] at h
    rcases h with ⟨_,hr⟩|⟨_,hl⟩
    · exact hr
    · cases (ho _ (hc.2.2.1 j)).unique hl hq

/-- Each row with no incident error satisfies its parity equation. -/
theorem clean_parity {i : Eqn n} (hc : CleanRow P b D i) :
    parity P (inputs (sense R)) i = b i := by
  apply parity_of_exact
  intro t
  obtain ⟨u,hu,huniq⟩ := hi _ (hc.1 t)
  obtain ⟨w,rfl,hw⟩ := into_clause (ha _ _ hu)
  refine ⟨w,⟨hw,(clause_arc ha ho hi hne (hc.2 t w hw) hw).mpr hu⟩,?_⟩
  rintro w' ⟨hw',hactive⟩
  have h := huniq (left w') ((clause_arc ha ho hi hne (hc.2 t w' hw') hw').mp hactive)
  exact Node.left.inj h

/-- A vertex with an incorrect arc affects at most sixteen parity equations. -/
theorem violation_count :
    (univ.filter fun i => parity P (inputs (sense R)) i ≠ b i).card ≤ 16*D.card := by
  obtain ⟨S,hs,hclean⟩ := dirty_rows P b D
  refine (card_le_card ?_).trans hs
  intro i h
  by_contra hn
  exact (mem_filter.mp h).2 (clean_parity ha ho hi hne (hclean i hn))

#print axioms clean_parity
#print axioms violation_count

end XorTour
