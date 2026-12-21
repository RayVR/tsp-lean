import BandLocal
import BandPay
import BandLinks

/-!
# A distribution on twelve samples

Each color connects all other vertices after root deletion and repair.
The repair sets partition the edges. Each internal star has each split four times.
-/

namespace RailBridge.Paired.CycleBand
open Finset

variable {m : ℕ} {k : Fin 4} {l : ℕ → Fin 6}

theorem connected (hm : 7 ≤ m) (hl : Labels m k l) (s : Sample) (b : Bool) :
    Away (graph (m := m)) 0 (color (paint (bit k l s.1)) b ∪ repair k l s) := by
  intro f hf
  have ht : Test k l s b f := hf
  let t := bit k l s.1
  let u := fun i => f (pos m i)
  obtain ⟨ha,hb,he⟩ := end_bits hm hl s.1
  have hall : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → u i = u j := by
    cases b
    · refine blue_connected hm t u ?_ ?_ (closing hm ht) (no_middle_zero hl s.1) ?_ ?_ ?_
      · intro j hj hj' h
        apply short ht hj hj'
        left
        change (t j ^^ t (j+1)) = false
        simp [h]
      · exact fun i hi hj h => chord ht hi hj (Or.inl h)
      · intro h₁ h₂
        have hh : t 2 ≠ t 0 := ha h₁
        exact Bool.eq_false_iff.mpr (fun h => hh (h₂.trans h.symm))
      · intro h₁ h₂
        have hh : t (m-1) ≠ t 0 := hb h₂
        exact Bool.eq_false_iff.mpr (fun h => hh (h₁.trans h.symm))
      · exact fun h _ _ h' => outer_repair hm ht (he h h')
    · refine red_connected hm t u (some_zero hm hl s.1) ?_ ?_ (closing hm ht)
        (inner_repair hl ht) ?_ ?_ ?_
      · intro j hj hj' h
        apply short ht hj hj'
        left
        exact (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide) _ _ h
      · exact fun i hi hj h => chord ht hi hj (Or.inl h)
      · intro h₁ h₂
        have hh : t 2 ≠ t 0 := ha h₁
        exact Bool.eq_true_of_not_eq_false (fun h => hh (h₂.trans h.symm))
      · intro h₁ h₂
        have hh : t (m-1) ≠ t 0 := hb h₂
        exact Bool.eq_true_of_not_eq_false (fun h => hh (h₁.trans h.symm))
      · exact fun h _ _ h' => outer_repair hm ht (he h h')
  intro i j hi hj
  have heq (a : City m) : pos m a.val = a := Fin.ext (pos_val (by omega))
  have h := hall i.val j.val (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)) (by omega)
    (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)) (by omega)
  simpa only [u,heq] using h

theorem twelve_samples (hm : 7 ≤ m) :
    ∃ (X : Fin 4 → Sample → Edge m → Bool) (H : Fin 4 → Sample → Finset (Edge m)),
      (∀ k s, Parity graph (X k s)) ∧
      (∀ k s b, Away graph 0 (color (X k s) b ∪ H k s)) ∧
      (∀ k (w : Edge m → ℝ), ∑ s, ∑ e ∈ H k s, w e = ∑ e, w e) ∧
      ∀ k (i : City m) (z : Fin 4 → ℝ),
        ∑ s, z (cutState (X k s ∘ ports i)) =
          4 * ∑ j, if j = (if i = 0 then k else 0) then 0 else z j := by
  choose l hl using fun k => exists_labels m hm k
  refine ⟨fun k s => paint (bit k (l k) s.1),fun k => repair k (l k),
    fun _ _ => paint_even hm _,fun k s b => connected hm (hl k) s b,
    fun k w => repair_sum w k (l k),?_⟩
  intro k i z
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib,local_sum hm (hl k)]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> ring

#print axioms connected
#print axioms twelve_samples
end RailBridge.Paired.CycleBand
