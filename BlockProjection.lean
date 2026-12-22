import BlockCuts

/-!
# Parity at a separator of three vertices

The sum of the three terminal degrees in one block is even.
Thus each coloring gives a coloring of a triangle with the same three tests for unequal colors.
The resulting ten triangles give the Petersen matching law.
-/

namespace Petersen.Blocks

open Finset RailBridge RailBridge.Paired RailBridge.Subdivision
noncomputable section

def flag (x : Wire → Bool) (p : Port) : Bool :=
  x (arm p false) ^^ x (arm p true)

def project (x : Wire → Bool) (p : Port) : Bool :=
  flag x (rotor (rotor p))

variable {x : Wire → Bool}

private theorem even_sum (y : Link → ℕ) :
    Even (∑ a : Point, ∑ d ∈ star piece a, y d) := by
  have hd : ∀ d, (univ.filter fun a =>
      decide ((piece d).1 = a) ≠ decide ((piece d).2 = a)).card = 2 := by decide +kernel
  simp only [Paired.star,sum_filter]
  rw [sum_comm]
  refine ⟨∑ d, y d, ?_⟩
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter,sum_const,hd,smul_eq_mul,two_mul]

/-- A piece with even degrees at its eight internal vertices has even total port degree. -/
theorem port_even (y : Link → ℕ)
    (hi : ∀ i : Fin 8, Even (∑ l ∈ star piece (.inr i), y l)) :
    Even (∑ j : Fin 3, (y (.inl (j,false)) + y (.inl (j,true)))) := by
  have h := even_sum y
  rw [Fintype.sum_sum_type] at h
  have ht : ∀ j, star piece (.inl j) = {.inl (j,false),.inl (j,true)} := by decide +kernel
  have he : Even (∑ i : Fin 8, ∑ l ∈ star piece (.inr i), y l) := by
    apply Finset.even_sum
    exact fun i _ => hi i
  have hc : Even (∑ j : Fin 3, ∑ l ∈ star piece (.inl j), y l) := by
    rw [Nat.even_iff] at he h ⊢
    omega
  simpa [ht] using hc

private theorem local_even (hx : Parity graph x) (v : City) :
    Even (∑ j : Fin 3, ((x (arm (incidence (v,j)) false)).toNat +
      (x (arm (incidence (v,j)) true)).toNat)) := by
  have h := port_even (fun l => (x (v,l)).toNat) (by
    intro i
    have ha := hx (.inr (v,i))
    rw [inner_star,sum_image (Prod.mk_right_injective v).injOn] at ha
    exact ha)
  simpa [arm] using h

private theorem even_flags (a b c d e f : Bool)
    (h : Even (a.toNat+b.toNat+(c.toNat+d.toNat)+(e.toNat+f.toNat))) :
    ((e ^^ f) ^^ (c ^^ d)) = (a ^^ b) :=
  (show ∀ a b c d e f : Bool,
    Even (a.toNat+b.toNat+(c.toNat+d.toNat)+(e.toNat+f.toNat)) →
    ((e ^^ f) ^^ (c ^^ d)) = (a ^^ b) by decide) a b c d e f h

theorem flag_project (hx : Parity graph x) (p : Port) :
    (project x p ^^ project x (rotor.symm p)) = flag x p := by
  unfold project
  rw [rotor.apply_symm_apply]
  obtain ⟨⟨v,j⟩,rfl⟩ := incidence.surjective p
  rw [rotate,rotate]
  have h := local_even hx v
  rw [Fin.sum_univ_three] at h
  fin_cases j
  · exact even_flags _ _ _ _ _ _ h
  · apply even_flags
    rw [add_comm,← add_assoc]
    exact h
  · apply even_flags
    rw [add_assoc,add_comm]
    exact h

private theorem agree (hx : Parity graph x) (e : Edge) :
    flag x (e,false) = flag x (e,true) := by
  have h := hx (.inl e)
  rw [outer_sum] at h
  exact (show ∀ a b c d : Bool, Even (a.toNat+b.toNat+(c.toNat+d.toNat)) →
    (a ^^ b) = (c ^^ d) by decide) _ _ _ _ h

theorem parity_project (hx : Parity graph x) :
    Parity (fun a : Port => (a.1,(rotor a).1)) (project x) := by
  intro e
  have h := agree hx e
  rw [← flag_project hx, ← flag_project hx] at h
  obtain ⟨_,_,hd,hu,_⟩ := LineCore.split rotor_ne e
  rw [rotation_star rotor_ne,← hu,sum_union hd,
    LineCore.side_sum_symm rotor_ne,LineCore.side_sum_symm rotor_ne]
  exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) →
    Even (a.toNat+b.toNat+(c.toNat+d.toNat)) by decide) _ _ _ _ h

/-- The bound needs only the fifteen marked pairs at the shared vertices. -/
theorem six_rows {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {X : Ω → Wire → Bool}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : ∀ i, Parity graph (X i))
    (hm : ∀ v, 2/3 ≤ sep p X (arm (v,false) false) (arm (v,false) true)) :
    6 ≤ (univ.filter fun i => 0 < p i).card := by
  refine six_positive (x := fun i => project (X i)) hp hs (fun i => parity_project (he i)) ?_
  intro v
  refine (hm v).trans_eq (sum_congr rfl fun i _ => congrArg (p i * ·) ?_)
  exact (show ∀ a b c d : Bool, (c ^^ d) = (a ^^ b) → diff a b = diff c d by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> simp [diff]) _ _ _ _ (flag_project (he i) (v,false))

/-- Six samples can be necessary on a simple quartic graph with no triangles, even before the rank test. -/
theorem obstruction :
    Fintype.card Site = 95 ∧ Fintype.card Wire = 190 ∧ Quartic graph ∧
    (∀ e, (graph e).1 ≠ (graph e).2) ∧
    (∀ a b, a ≠ b → (star graph a ∩ star graph b).card ≤ 1) ∧ SixCuts graph ∧
    (∀ e f d b c k, endpoint (graph e) b = endpoint (graph f) (!c) →
      endpoint (graph f) c = endpoint (graph d) (!k) →
      endpoint (graph d) k ≠ endpoint (graph e) (!b)) ∧
    ∃ A B : Site → Wire, (∀ v, A v ∈ star graph v ∧ B v ∈ star graph v ∧ A v ≠ B v) ∧
      ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X : Ω → Wire → Bool),
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∀ i, Parity graph (X i)) →
      (∀ v, 2/3 ≤ sep p X (A v) (B v)) → 6 ≤ (univ.filter fun i => 0 < p i).card := by
  have hn : Fintype.card Site = 95 := by simp [Site,City,Edge]
  refine ⟨hn,by simp [Wire,Link,City],quartic,loopless,six.simple quartic (by omega),six,
    triangle_free,?_⟩
  have hm (v : Site) : ∃ a b, (a ∈ star graph v ∧ b ∈ star graph v ∧ a ≠ b) ∧
      ∀ e, v = .inl e → a = arm (e,false) false ∧ b = arm (e,false) true := by
    rcases v with e|w
    · refine ⟨arm (e,false) false, arm (e,false) true, ⟨?_,?_,?_⟩,?_⟩
      · rw [outer_star]
        exact mem_image.mpr ⟨(false,false),mem_univ _,rfl⟩
      · rw [outer_star]
        exact mem_image.mpr ⟨(false,true),mem_univ _,rfl⟩
      · simp [arm]
      · rintro j hj
        cases hj
        exact ⟨rfl,rfl⟩
    · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp
        (show 1 < (star graph (.inr w)).card by rw [degree]; decide)
      exact ⟨a,b,⟨ha,hb,hab⟩,by simp⟩
  choose A B h using hm
  refine ⟨A,B,fun v => (h v).1,?_⟩
  intro Ω _ p X hp hs he hq
  apply six_rows hp hs he
  intro e
  obtain ⟨ha,hb⟩ := (h (.inl e)).2 e rfl
  rw [← ha,← hb]
  exact hq _

#print axioms obstruction
#print axioms port_even
#print axioms flag_project
#print axioms parity_project
#print axioms six_rows

end
end Petersen.Blocks
