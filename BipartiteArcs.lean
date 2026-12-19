import ArcLabels

/-!
# Two families of cycles with three selected ports on each cycle

The permutation at each position matches two sets of cycles.
Interchange positions zero and one at the right ends of the unit edges.
-/

namespace PortArcs.Bipartite

open Finset FundamentalMatch

abbrev City (A : Type) (n : ℕ) := Bool × A × Fin (n + 3)

variable {A : Type} {n : ℕ}

def rotate : Equiv.Perm (City A n) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1))

def switch (i : Fin (n + 3)) := Equiv.swap 0 1 i

def rail (P : Fin (n + 3) → Equiv.Perm A) : City A n → City A n
  | (false, a, i) => (true, P i a, switch i)
  | (true, a, i) => (false, (P (switch i)).symm a, switch i)

def color (v : City A n) : Fin 3 :=
  if v.2.2 = 0 then 2 else if v.2.2 = 1 then (if v.1 then 1 else 0)
  else (if v.1 then 0 else 1)

def core [Fintype A] : Finset (City A n) :=
  univ.filter fun v => v.2.2.val < 3

theorem rail_matching (P : Fin (n + 3) → Equiv.Perm A) : IsMatching (rail P) := by
  constructor
  · rintro ⟨b,a,i⟩
    cases b <;> simp [rail, switch]
  · rintro ⟨b,a,i⟩
    cases b <;> simp [rail]

theorem rotate_ne (v : City A n) : rotate v ≠ v := by
  rintro he
  have heq : v.2.2 + 1 = v.2.2 := congrArg (fun u : City A n => u.2.2) he
  have hone : (1 : Fin (n + 3)) ≠ 0 := by
    exact Fin.ne_of_val_ne (show 1 ≠ 0 by decide)
  exact hone (add_eq_left.mp heq)

#print axioms rail_matching
#print axioms rotate_ne


/-- A Boolean function on `Fin (n + 3)` that has the same value at consecutive indices is constant. -/
private lemma add_one_const {n : ℕ} (h : Fin (n + 3) → Bool)
    (hstep : ∀ i : Fin (n + 3), h (i + 1) = h i) (i j : Fin (n + 3)) : h i = h j := by
  have hnat : ∀ k : ℕ, h (k : Fin (n + 3)) = h 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.cast_succ, hstep, ih]
  simpa [Fin.cast_val_eq_self] using (hnat i.val).trans (hnat j.val).symm

/-- The first three permutations suffice for connectivity. -/
theorem connected_core {A : Type} [Fintype A] {n : ℕ} (P : Fin (n + 3) → Equiv.Perm A)
    (hc : ∀ f g : A → Bool,
      (∀ a (i : Fin (n + 3)), i.val < 3 → f a = g ((P i) a)) → ∀ a b, f a = f b) :
    Core rotate (rail P) core := by
  constructor
  · rintro ⟨b, a, i⟩
    have hsw : i.val < 3 ↔ (switch i).val < 3 := by
      by_cases h0 : i = 0
      · subst h0
        simp [switch, Fin.val_one']
      by_cases h1 : i = 1
      · subst h1
        simp [switch, Fin.val_one']
      simp [switch, Equiv.swap_apply_of_ne_of_ne h0 h1]
    cases b <;> simpa [core, rail] using hsw
  · intro h hrot hcore
    have hind (b : Bool) (a : A) (i j : Fin (n + 3)) : h (b, a, i) = h (b, a, j) :=
      add_one_const (fun k => h (b, a, k)) (fun k => hrot (b, a, k)) i j
    let f : A → Bool := fun a => h (false, a, 0)
    let g : A → Bool := fun a => h (true, a, 0)
    have hfg : ∀ a (i : Fin (n + 3)), i.val < 3 → f a = g ((P i) a) := by
      intro a i hi
      have hmem : (false, a, i) ∈ core := by simp [core, hi]
      calc f a = h (false, a, i) := hind false a 0 i
        _ = h (true, P i a, switch i) := hcore (false, a, i) hmem
        _ = g (P i a) := hind true (P i a) (switch i) 0
    have hf : ∀ a b, f a = f b := hc f g hfg
    have hval : ∀ u : City A n, h u = f (if u.1 then (P 0).symm u.2.1 else u.2.1) := by
      rintro ⟨b, a, i⟩
      cases b
      · exact hind false a i 0
      · have h0 : f ((P 0).symm a) = g a := by
          simpa using hfg ((P 0).symm a) 0 (by simp)
        exact (hind true a i 0).trans h0.symm
    intro u v
    rw [hval u, hval v]
    exact hf _ _

/-- Right addition connects the two sets of `n + 3` cycles. -/
theorem addRight_connected {n : ℕ} (f g : Fin (n + 3) → Bool)
    (h : ∀ a (i : Fin (n + 3)), i.val < 3 → f a = g ((Equiv.addRight i) a)) :
    ∀ a b, f a = f b := by
  refine add_one_const f fun a => ?_
  have h0 : f (a + 1) = g (a + 1) := by
    simpa using h (a + 1) 0 (by simp)
  have h1 : f a = g (a + 1) := by
    simpa using h a 1 (by simp)
  exact h0.trans h1.symm

#print axioms connected_core
#print axioms addRight_connected

end PortArcs.Bipartite
