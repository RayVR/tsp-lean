import PortJunction
import PortTrace

/-!
# Connect full red shores across four ports

Connect two shores across all four ports in the full red mode.
The red graph is connected if the two shores have no common partition.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F} {x : Fin 3 → ℝ} {t : ℝ} {p q : Split → ℝ}

private lemma mate_inj_ne :
    Function.Injective mate ∧ ∀ k, mate k ≠ (false, false) := by
  decide

private lemma not_all_two (k : Fin 3) :
    ¬ ∀ p : Port, p = (false, false) ∨ p = mate k := by
  intro hall
  rcases hall (mate (k + 1)) with h0 | h1
  · exact mate_inj_ne.2 (k + 1) h0
  · exact (by decide : ∀ k : Fin 3, k + 1 ≠ k) k (mate_inj_ne.1 h1)

/-- Two full red shores with different `Split` values connect across all four ports. -/
theorem full_red_connected {i j : Split} {S H : Finset E} {T J : Finset F}
    (hl : FullRed g a i S H) (hr : FullRed h b j T J)
    (hij : ∀ k, i = some k → j ≠ some k) :
    Connected (junction g a h b)
      ((S ∪ H).disjSum ((T ∪ J).disjSum (univ : Finset Port))) := by
  intro f hf
  have hL := hl.red (f ∘ Sum.inl) fun e he => hf (.inl e) (by simp [he])
  have hR := hr.red (f ∘ Sum.inr) fun e he => hf (.inr (.inl e)) (by simp [he])
  have hbridge : ∀ p : Port, f (.inl (a p)) = f (.inr (b p)) := fun p =>
    hf (.inr (.inr p)) (by simp)
  rcases hL with hLc | ⟨k, hi, hpk⟩ <;> rcases hR with hRc | ⟨l, hj, hpl⟩
  · rintro (u | u) (v | v)
    · exact hLc u v
    · exact (hLc u (a (false, false))).trans
        ((hbridge (false, false)).trans (hRc (b (false, false)) v))
    · exact (hRc u (b (false, false))).trans
        ((hbridge (false, false)).symm.trans (hLc (a (false, false)) v))
    · exact hRc u v
  · exfalso
    refine not_all_two l fun p => (hpl p).mp ?_
    change f (.inr (b p)) = f (.inr (b (false, false)))
    rw [← hbridge p, ← hbridge (false, false)]
    exact hLc _ _
  · exfalso
    refine not_all_two k fun p => (hpk p).mp ?_
    change f (.inl (a p)) = f (.inl (a (false, false)))
    rw [hbridge p, hbridge (false, false)]
    exact hRc _ _
  · exfalso
    have heq : (f ∘ Sum.inr) (b (mate k)) = (f ∘ Sum.inr) (b (false, false)) := by
      change f (.inr (b (mate k))) = f (.inr (b (false, false)))
      rw [← hbridge (mate k), ← hbridge (false, false)]
      exact (hpk (mate k)).mpr (Or.inr rfl)
    rcases (hpl (mate k)).mp heq with h0 | h1
    · exact mate_inj_ne.2 k h0
    · exact hij k hi (hj.trans (congrArg some (mate_inj_ne.1 h1).symm))

#print axioms full_red_connected

end RailBridge.TwoPort
