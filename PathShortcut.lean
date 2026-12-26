import RealTourExchange
import Mathlib.Data.ZMod.Basic

/-!
# Metric shortcuts for any prescribed parity

From a list of edges, select a matching on its odd vertices.
One matching works for all symmetric metrics.
-/

namespace PathMinimum

variable {V : Type}

/-- Evaluate a price on all edges, with repetitions. -/
def edgeSum {A : Type} [AddCommMonoid A] (c : V → V → A) (J : List (V × V)) : A :=
  (J.map fun e => c e.1 e.2).sum

@[simp] theorem edgeSum_nil {A : Type} [AddCommMonoid A] (c : V → V → A) :
    edgeSum c [] = 0 := rfl

@[simp] theorem edgeSum_cons {A : Type} [AddCommMonoid A] (c : V → V → A)
    (a b : V) (J : List (V × V)) :
    edgeSum c ((a,b) :: J) = c a b + edgeSum c J := rfl

variable [DecidableEq V]

def hits (v a b : V) : ℕ := (if a = v then 1 else 0) + (if b = v then 1 else 0)

theorem hits_symm (v a b : V) : hits v a b = hits v b a := Nat.add_comm _ _

private theorem take_edge (v : V) (J : List (V × V)) (h : 0 < edgeSum (hits v) J) :
    ∃ w L, L.length + 1 = J.length ∧
      ∀ {A : Type} [AddCommMonoid A] (c : V → V → A), (∀ a b, c a b = c b a) →
        edgeSum c J = c v w + edgeSum c L := by
  induction J with
  | nil => simp at h
  | cons e J ih =>
    obtain ⟨a,b⟩ := e
    by_cases ha : a = v
    · subst a
      exact ⟨b,J,rfl,fun _ _ => rfl⟩
    by_cases hb : b = v
    · subst b
      exact ⟨a,J,rfl,fun c hs => by rw [edgeSum_cons,hs a v]⟩
    obtain ⟨w,L,hl,he⟩ := ih (by simpa [hits,ha,hb] using h)
    exact ⟨w,(a,b)::L,by simp [hl],fun c hs => by
      rw [edgeSum_cons,he c hs,edgeSum_cons,add_left_comm]⟩

/-- Shortcut repeated ends until only the odd vertices remain.
The cost comparison holds for all symmetric metrics at once. -/
theorem shortcut_join (J : List (V × V)) :
    ∃ K : List (V × V), (∀ v, edgeSum (hits v) K ≤ 1) ∧
      (∀ v, (↑(edgeSum (hits v) K) : ZMod 2) = ↑(edgeSum (hits v) J)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) → edgeSum c K ≤ edgeSum c J := by
  induction J using WellFounded.induction (measure List.length).wf with
  | h J ih =>
    by_cases h : ∀ v, edgeSum (hits v) J ≤ 1
    · exact ⟨J,h,fun _ => rfl,fun _ _ _ _ => le_rfl⟩
    push_neg at h
    obtain ⟨v,hv⟩ := h
    obtain ⟨a,L,hl,he⟩ := take_edge v J (by omega)
    by_cases ha : a = v
    · subst a
      obtain ⟨K,hK,hpar,hle⟩ := ih L (show L.length < J.length by omega)
      refine ⟨K,hK,fun u => ?_,fun c hs hd ht => ?_⟩
      · rw [hpar,he _ (hits_symm u)]
        by_cases h : v = u <;> simp [hits,h,show (2 : ZMod 2) = 0 by decide]
      · rw [he _ hs,hd,zero_add]
        exact hle c hs hd ht
    have hL : 0 < edgeSum (hits v) L := by
      rw [he _ (hits_symm v)] at hv
      simp [hits,ha] at hv
      exact hv
    obtain ⟨b,M,hm,hf⟩ := take_edge v L hL
    obtain ⟨K,hK,hpar,hle⟩ := ih ((a,b)::M)
      (show ((a,b)::M).length < J.length by simp only [List.length_cons]; omega)
    refine ⟨K,hK,fun u => ?_,fun c hs hd ht => ?_⟩
    · have hhit : hits u v a + hits u v b = hits u a b + 2 * (if v = u then 1 else 0) := by
        unfold hits
        omega
      rw [hpar,he _ (hits_symm u),hf _ (hits_symm u),edgeSum_cons,← add_assoc,hhit]
      simp [show (2 : ZMod 2) = 0 by decide]
    · apply (hle c hs hd ht).trans
      rw [he _ hs,hf _ hs,edgeSum_cons,← add_assoc,hs v a]
      exact add_le_add_right (ht _ _ _) _

#print axioms shortcut_join

end PathMinimum
