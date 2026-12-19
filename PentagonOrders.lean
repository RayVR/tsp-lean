import PentagonSides

/-!
# The cyclic orders on the second pentagon

Label zero has position zero. The positions of labels one to three give the order.
The triples give the sides for the two possible parities of the last walk.
-/

namespace ChordLift.Pentagon

def right (p : Fin 5 → Fin 5) (d : Bool) : Fin 3 → ℕ :=
  let key := 100 * (p 1).val + 10 * (p 2).val + (p 3).val
  if key = 123 then (if d then three 20 9 29 else three 20 9 18) else
  if key = 124 then (if d then three 20 9 29 else three 20 9 26) else
  if key = 132 then (if d then three 20 13 25 else three 11 13 22) else
  if key = 134 then (if d then three 20 13 25 else three 20 13 26) else
  if key = 142 then (if d then three 11 26 17 else three 11 5 22) else
  if key = 143 then (if d then three 11 26 17 else three 11 5 18) else
  if key = 213 then (if d then three 22 11 29 else three 22 11 13) else
  if key = 214 then (if d then three 22 11 29 else three 22 11 5) else
  if key = 231 then (if d then three 22 13 27 else three 22 13 11) else
  if key = 234 then (if d then three 9 18 27 else three 22 18 5) else
  if key = 241 then (if d then three 22 5 19 else three 22 5 11) else
  if key = 243 then (if d then three 9 26 19 else three 22 26 13) else
  if key = 312 then (if d then three 18 11 25 else three 18 11 9) else
  if key = 314 then (if d then three 18 11 25 else three 18 20 5) else
  if key = 321 then (if d then three 18 9 27 else three 18 9 20) else
  if key = 324 then (if d then three 13 22 27 else three 18 22 5) else
  if key = 341 then (if d then three 13 26 23 else three 13 26 20) else
  if key = 342 then (if d then three 13 26 23 else three 13 26 22) else
  if key = 412 then (if d then three 26 11 17 else three 26 20 9) else
  if key = 413 then (if d then three 26 11 17 else three 26 20 13) else
  if key = 421 then (if d then three 26 9 19 else three 5 22 11) else
  if key = 423 then (if d then three 5 22 19 else three 26 22 13) else
  if key = 431 then (if d then three 5 18 23 else three 5 18 11) else
  if d then three 5 18 23 else three 5 18 9

private def positions (a b c e i : Fin 5) : Fin 5 :=
  if i = 0 then 0 else if i = 1 then a else if i = 2 then b else if i = 3 then c else e

private theorem check :
    ∀ a b c e : Fin 5, [0,a,b,c,e].Nodup →
    ∀ d, sides_ok (positions a b c e) d (right (positions a b c e) d) ∧
      joins (positions a b c e) d (right (positions a b c e) d) := by
  decide +kernel

theorem right_ok {p : Fin 5 → Fin 5} (hp : Function.Injective p) (h0 : p 0 = 0) (d : Bool) :
    sides_ok p d (right p d) ∧ joins p d (right p d) := by
  have he : positions (p 1) (p 2) (p 3) (p 4) = p := by
    funext i
    fin_cases i <;> simp [positions,h0]
  rw [← he]
  apply check
  rw [← h0]
  exact List.Nodup.map hp (by decide : ([0,1,2,3,4] : List (Fin 5)).Nodup)

#print axioms right_ok

end ChordLift.Pentagon

namespace ChordLift.Pentagon

open Finset

private theorem side_symm (m : ℕ) (i j : Fin 5) : side m i j = side m j i := by
  simp only [side,or_comm]

private theorem side_diag (m : ℕ) (i : Fin 5) : side m i i = 0 := by
  have h : i + 1 ≠ i := (by decide : ∀ i : Fin 5, i + 1 ≠ i) i
  simp [side,h]

private theorem internal_symm (p : Fin 5 → Fin 5) (r : Bool → Fin 3 → ℕ)
    (d s) (u v : Bool × Fin 5) : internal p r d s u v = internal p r d s v u := by
  rcases u with ⟨x,i⟩
  rcases v with ⟨y,j⟩
  cases x <;> cases y <;> simp [internal,side_symm,eq_comm]
  all_goals by_cases h : i = j <;> simp [h,eq_comm]

private theorem side_bound {p : Fin 5 → Fin 5} {d : Bool} {m : Fin 3 → ℕ}
    (h : sides_ok p d m) (i j : Fin 5) :
    ((∑ s, side (m s) i j : ℕ) : ℝ) ≤ 4 * (if i + 1 = j ∨ j + 1 = i then 1/2 else 0) := by
  split
  · norm_num
    rename_i he
    rcases he with h1 | h1
    · subst j; exact_mod_cast h.2 i
    subst i
    simp_rw [fun s => side_symm (m s) (j+1) j]
    exact_mod_cast h.2 j
  · rename_i he
    push_neg at he
    simp [side,he.1,he.2]

private theorem internal_parity {p : Fin 5 → Fin 5} {d : Bool} {r : Bool → Fin 3 → ℕ}
    (hr : sides_ok p d (r d)) (s : Fin 3) (u : Bool × Fin 5) :
    Even ((∑ v, internal p r d s u v) +
      if u = (false,0) ∨ u = (true,0) then (if d ∧ s = 2 then 0 else 1) else 0) := by
  rcases u with ⟨b,i⟩
  rw [Nat.even_iff,Fintype.sum_prod_type,Fintype.sum_bool]
  cases b
  · simpa [internal,attachment,add_comm] using (left_ok d).1 s i
  simpa [internal,attachment,add_comm] using hr.1 s i

private theorem internal_bound {p : Fin 5 → Fin 5} {d : Bool} {r : Bool → Fin 3 → ℕ}
    (hr : sides_ok p d (r d)) (u v : Bool × Fin 5) :
    ((∑ s, internal p r d s u v : ℕ) : ℝ) ≤ 4 *
      (if (u = (false,0) ∧ v = (true,0)) ∨ (u = (true,0) ∧ v = (false,0))
      then 0 else pentagonPair p u v) := by
  rcases u with ⟨b,i⟩
  rcases v with ⟨c,j⟩
  cases b <;> cases c <;> simp [internal,pentagonPair]
  · simpa using side_bound (left_ok d) i j
  case true.true => simpa using side_bound hr (p i) (p j)
  all_goals
    by_cases h : i = j
    · subst j
      by_cases hi : i = 0
      · subst i; simp [rail]
      simpa [hi] using (show ((∑ s, rail d s i : ℕ) : ℝ) ≤ 4 from by exact_mod_cast rail_ok.2 d i)
    by_cases hi : i = 0
    · subst i; simp [h,Ne.symm h]
    simp [h,hi]

theorem three_states {p : Fin 5 → Fin 5} (hp : Function.Injective p) (h0 : p 0 = 0) :
    ThreeStates (false,0) (true,0)
      (fun i j => if (i = (false,0) ∧ j = (true,0)) ∨ (i = (true,0) ∧ j = (false,0))
        then 0 else pentagonPair p i j) (internal p (right p)) := by
  refine ⟨internal_symm _ _, ?_, fun d => connected (right_ok hp h0 d).2,
    fun d => internal_parity (right_ok hp h0 d).1, fun d => internal_bound (right_ok hp h0 d).1, ?_⟩
  · intro d s i
    simp [internal,side_diag]
  rintro d s ⟨b,i⟩ ⟨c,j⟩ he
  cases b <;> cases c <;> simp [pentagonPair] at he
  all_goals split_ifs at he <;> norm_num at he
  all_goals subst j; simp_all [internal,rail_ok.1]

#print axioms three_states

end ChordLift.Pentagon
