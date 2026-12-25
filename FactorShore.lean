import GirthPrice.Growth
import QuarticFactors

/-!
# Separate visits to a branch of a tree

Let the edges of one factor give a Hamiltonian cycle. Contract the cycles
of the other factor. Suppose the simple quotient is a tree.
At each branch the Hamiltonian cycle enters at least twice.
One edge of the second factor distinguishes two visits to that branch.
-/

namespace RailBridge.FactorTree

open Finset Uniform

variable {V E W : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A : Finset E}

/-- Inside a shore with four or more crossings, a two-factor has
at least two components. -/
private theorem separate (hdeg : ∀ q : V → ℕ,
    (∑ e ∈ A, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    (U : Finset V) (hne : U.Nonempty) (hc : 4 ≤ (A ∩ border g U).card) :
    ∃ f : V → Bool, (∀ x ∉ U, f x = false) ∧
      (∀ e ∈ A ∩ inside g U, f (g e).1 = f (g e).2) ∧
      ∃ a ∈ U, ∃ b ∈ U, f a ≠ f b := by
  have he : 2 * U.card = 2 * (A ∩ inside g U).card + (A ∩ border g U).card := by
    let q (v : V) := if v ∈ U then 1 else 0
    have hq : (∑ v, q v) = U.card := by
      unfold q
      rw [← card_filter,filter_mem_eq_inter,univ_inter]
    rw [← hq,← hdeg]
    rw [← filter_mem_eq_inter,← filter_mem_eq_inter,card_filter,card_filter,mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : (g e).1 ∈ U <;> by_cases k : (g e).2 ∈ U <;> simp [q,h,k]
  have hj : ¬Joins g A U := fun h => by
    have := selected_connected_edges hne h
    omega
  unfold Joins paths at hj
  change ¬∀ a ∈ U, ∀ b ∈ U, ∀ f : V → Bool,
    (∀ e ∈ A ∩ inside g U, f (g e).1 = f (g e).2) → f a = f b at hj
  push_neg at hj
  obtain ⟨a,ha,b,hb,f,hf,hab⟩ := hj
  refine ⟨fun v => if v ∈ U then f v else false,fun x hx => if_neg hx,?_,a,ha,b,hb,?_⟩
  · intro e he
    obtain ⟨hl,hr⟩ := mem_inside.mp (mem_inter.mp he).2
    simp only [if_pos hl,if_pos hr,hf e he]
  simpa only [if_pos ha,if_pos hb] using hab

private theorem above {p : W → W} {d : W → ℕ} {r : W}
    (hr : p r = r) (hd : ∀ i, i ≠ r → d (p i) < d i)
    {i j : W} (h : ∃ n : ℕ, p^[n] j = i) : i = j ∨ d i < d j := by
  obtain ⟨n,h⟩ := h
  induction n generalizing j with
  | zero => exact .inl h.symm
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have h' := ih h
    by_cases hj : j = r
    · simpa [hj,hr] using h'
    have := hd j hj
    rcases h' with e|e
    · exact .inr (e.symm ▸ this)
    exact .inr (by omega)

private theorem leave {p : W → W} {i a b : W}
    (hab : a = b ∨ p a = b ∨ p b = a)
    (ha : ∃ n : ℕ, p^[n] a = i) (hb : ¬∃ n : ℕ, p^[n] b = i) :
    a = i ∧ b = p i := by
  rcases hab with h|h|h
  · exact False.elim (hb (h ▸ ha))
  · obtain ⟨n,h'⟩ := ha
    cases n with
    | zero =>
      have he : a = i := h'
      exact ⟨he,by rw [← he,h]⟩
    | succ n => exact False.elim (hb ⟨n,by rwa [Function.iterate_succ_apply,h] at h'⟩)
  obtain ⟨n,h'⟩ := ha
  exact False.elim (hb ⟨n+1,by rwa [Function.iterate_succ_apply,h]⟩)

/-- A cut supported on the branch separates two visits. On the Hamiltonian
cycle it uses only edges from the child to the parent. -/
theorem branch_cut (hc : Connected g A)
    (hdeg : ∀ q : V → ℕ, (∑ e ∈ A, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    {c : V → W} (hs : Function.Surjective c)
    (hb : ∀ e ∈ Aᶜ, c (g e).1 = c (g e).2)
    (hj : ∀ f : V → Bool, (∀ e ∈ Aᶜ, f (g e).1 = f (g e).2) →
      ∀ u v, c u = c v → f u = f v)
    {p : W → W} {d : W → ℕ} {r : W} (hr : p r = r)
    (hd : ∀ i, i ≠ r → d (p i) < d i)
    (ht : ∀ e ∈ A, c (g e).1 = c (g e).2 ∨
      p (c (g e).1) = c (g e).2 ∨ p (c (g e).2) = c (g e).1)
    (i : W) (hi : i ≠ r) :
    ∃ (z : V → Bool) (b : E), b ∈ Aᶜ ∧ c (g b).1 = i ∧ z (g b).1 ≠ z (g b).2 ∧
      (∀ v, z v = true → c v = i ∨ d i < d (c v)) ∧
      (∀ e ∈ A, z (g e).1 ≠ z (g e).2 →
        (c (g e).1 = i ∧ c (g e).2 = p i) ∨ (c (g e).2 = i ∧ c (g e).1 = p i)) := by
  classical
  let U := univ.filter fun v => ∃ n : ℕ, p^[n] (c v) = i
  have mem (v) : v ∈ U ↔ ∃ n : ℕ, p^[n] (c v) = i := by simp [U]
  obtain ⟨v,hv⟩ := hs i
  have hne : U.Nonempty := ⟨v,(mem v).mpr ⟨0,hv⟩⟩
  have hn : U ≠ univ := by
    obtain ⟨w,hw⟩ := hs r
    intro h
    obtain ⟨n,he⟩ := (mem w).mp (by rw [h]; exact mem_univ _)
    rw [hw,Function.iterate_fixed hr] at he
    exact hi he.symm
  have hsub : border g U ⊆ A := by
    intro e he
    by_contra he'
    apply mem_border.mp he
    rw [mem,mem,hb e (mem_compl.mpr he')]
  obtain ⟨z,hout,hz,a,ha,b,hb',hab⟩ := separate hdeg U hne
    (by rw [inter_eq_right.mpr hsub]; exact h4 U hne hn)
  have ends (e) (he : e ∈ A) (hne' : z (g e).1 ≠ z (g e).2) :
      ((g e).1 ∈ U ∧ (g e).2 ∉ U ∧ c (g e).1 = i ∧ c (g e).2 = p i) ∨
      ((g e).2 ∈ U ∧ (g e).1 ∉ U ∧ c (g e).2 = i ∧ c (g e).1 = p i) := by
    by_cases h : (g e).1 ∈ U
    · have k : (g e).2 ∉ U := fun k => hne'
        (hz e (mem_inter.mpr ⟨he,mem_inside.mpr ⟨h,k⟩⟩))
      exact .inl ⟨h,k,leave (ht e he) ((mem _).mp h) (mt (mem _).mpr k)⟩
    have k : (g e).2 ∈ U := by
      by_contra k
      exact hne' ((hout _ h).trans (hout _ k).symm)
    have hm := ht e he
    exact .inr ⟨k,h,leave (hm.imp Eq.symm Or.symm) ((mem _).mp k) (mt (mem _).mpr h)⟩
  have hex : ∃ e ∈ Aᶜ, c (g e).1 = i ∧ z (g e).1 ≠ z (g e).2 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    let f x := if c x = i then z x else false
    have hh (x) (hx : c x = i) : z x = z v := by
      have he := hj f (by
        intro e he
        have hci := hb e he
        by_cases h' : c (g e).1 = i
        · simp [f,← hci,h',h e he h']
        simp [f,← hci,h']) x v (hx.trans hv.symm)
      simpa [f,hx,hv] using he
    let y x := if x ∈ U then z x else z v
    have ht' : ∀ e ∈ A, y (g e).1 = y (g e).2 := by
      intro e he
      by_cases hl : (g e).1 ∈ U
      · by_cases hk : (g e).2 ∈ U
        · simp [y,hl,hk,hz _ (mem_inter.mpr ⟨he,mem_inside.mpr ⟨hl,hk⟩⟩)]
        have hw := leave (ht e he) ((mem _).mp hl) (mt (mem _).mpr hk)
        simp [y,hl,hk,hh _ hw.1]
      by_cases hk : (g e).2 ∈ U
      · have hm := ht e he
        have hw := leave (p := p) (hm.imp Eq.symm Or.symm) ((mem _).mp hk) (mt (mem _).mpr hl)
        simp [y,hl,hk,hh _ hw.1]
      simp [y,hl,hk]
    apply hab
    simpa [y,ha,hb'] using hc y ht' a b
  obtain ⟨e,he,hi',hne'⟩ := hex
  refine ⟨z,e,he,hi',hne',fun u hu => ?_,fun e he hn' => ?_⟩
  · have hm : u ∈ U := by
      apply Classical.byContradiction
      intro hu'
      rw [hout _ hu'] at hu
      contradiction
    exact (above hr hd ((mem _).mp hm)).imp_left Eq.symm
  exact (ends e he hn').imp (fun h => h.2.2) (fun h => h.2.2)

#print axioms branch_cut

end RailBridge.FactorTree
