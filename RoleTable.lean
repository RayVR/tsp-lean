import PriceOptimal

/-!
# A metric with structural roles in its vertex potentials

The potential depends only on the role of a city in the construction.
It is independent of the permutations and the equation signs.
-/

namespace XorTour
open XorExpansion TripleMetric Finset
noncomputable section

variable {n : ℕ}

/-- The two external ports use different digits. The middle port has potential zero. -/
def potential (u : City (Node n)) : ℕ :=
  if u.2 = 0 then 16 * (tag u.1 + 1)
  else if u.2 = 1 then 0 else request (fun _ => Equiv.refl _) u.1 + 1

theorem request_lt (P : Ports n) (u : Node n) : request P u < 8 := tag_lt _

theorem potential_le (u : City (Node n)) : potential u ≤ 128 := by
  have := tag_lt u.1
  have := request_lt (fun _ => Equiv.refl _) u.1
  unfold potential
  split_ifs <;> omega

variable (P : Ports n) (b : Eqn n → Bool)

/-- The gauge adds the same total to each tour after the scale change. -/
def table (u v : City (Node n)) : ℕ :=
  if u = v then 0 else 512 * price P b u v + potential u + potential v

theorem table_lt (u v : City (Node n)) : table P b u v < 65536 := by
  have := potential_le u
  have := potential_le v
  have := charge_le P b u v
  unfold table price
  split_ifs <;> omega

theorem table_charge (u v : City (Node n)) (h : u ≠ v) :
    (table P b u v : ℝ) = 512 * (price P b u v : ℝ) + potential u + potential v := by
  simp [table,h]

theorem table_symm (u v : City (Node n)) : table P b u v = table P b v u := by
  rw [table,table,price_symm P b u v]
  split_ifs <;> first | omega | simp_all

theorem table_metric :
    (∀ u, table P b u u = 0) ∧ (∀ u v, u ≠ v → 0 < table P b u v) ∧
    (∀ u v, table P b u v = table P b v u) ∧
    (∀ u v w, table P b u w ≤ table P b u v + table P b v w) := by
  refine ⟨fun u => if_pos rfl,?_,table_symm P b,?_⟩
  · intro u v h
    rw [table,if_neg h]
    have := price_ge P b h
    omega
  intro u v w
  by_cases h : u = v
  · subst u
    simp [table]
  by_cases h' : v = w
  · subst w
    simp [table]
  rw [table,table,table,if_neg h,if_neg h']
  have := price_triangle P b u v w
  split <;> omega

end

/-- Test one entry of the matrix. A nonzero digit names a role plus one. -/
def selected (m : ℕ) : Bool :=
  let r := m % 512
  decide ((m / 512 = 32 ∨ m / 512 = 33) ∧
    (r / 16 = 0 ∨ r % 16 = 0 ∨ r / 16 = r % 16))

section
variable {n : ℕ} (P : Ports n) (b : Eqn n → Bool)

theorem selected_iff (u v : City (Node n)) :
    selected (table P b u v) = true ↔
      u ≠ v ∧ (unit (Arc P b) u v ∨ unit shortcut u v) ∧
      ((potential u + potential v) / 16 = 0 ∨
        (potential u + potential v) % 16 = 0 ∨
        (potential u + potential v) / 16 = (potential u + potential v) % 16) := by
  by_cases h : u = v
  · subst v
    simp [table,selected]
  have := potential_le u
  have := potential_le v
  rw [table,if_neg h,price,if_neg h]
  simp only [selected,decide_eq_true_eq,charge,h,not_false_eq_true,true_and]
  have hr : potential u + potential v < 512 := by omega
  rw [and_iff_right h,add_assoc (512 * _),Nat.mul_add_div (by decide : 512 > 0),
    Nat.mul_add_mod,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]
  by_cases hu : unit (Arc P b) u v
  · simp [hu]
  by_cases hv : unit shortcut u v <;> norm_num [hu,hv]

theorem selected_internal {u v : City (Node n)} (hu : internal u v) :
    selected (table P b u v) = true := by
  refine (selected_iff P b u v).mpr ⟨?_,Or.inl (Or.inl hu),?_⟩
  · intro he
    subst v
    rcases hu.2 with h|h|h|h <;> omega
  have := request_lt (fun _ => Equiv.refl _) u.1
  have := request_lt (fun _ => Equiv.refl _) v.1
  rcases hu.2 with h|h|h|h <;> simp [potential,h.1,h.2] <;> omega

theorem selected_external {u v : City (Node n)} (hu : u.2 = 2) (hv : v.2 = 0) :
    selected (table P b u v) = true ↔
      (Arc P b u.1 v.1 ∨ shortcut u.1 v.1) ∧ tag v.1 = request P u.1 := by
  have h : u ≠ v := by intro he; subst v; omega
  rw [selected_iff]
  have h₁ := tag_lt v.1
  have h₂ := request_lt P u.1
  simp only [unit,internal,directed,potential,hu,hv,request_independent (fun _ => Equiv.refl _) P]
  have hr : request P u.1 + 1 < 16 := by omega
  rw [if_neg (by decide : (2:Fin 3) ≠ 0),if_neg (by decide : (2:Fin 3) ≠ 1),if_true,
    Nat.add_mul_div_left _ _ (by decide : 0 < 16),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]
  simp [h,show (2:Fin 3) ≠ 0 by decide,show (0:Fin 3) ≠ 2 by decide,
    show (2:Fin 3) ≠ 1 by decide,eq_comm (a := request P u.1)]

#print axioms table_metric
#print axioms selected_internal
#print axioms selected_external
end
end XorTour
