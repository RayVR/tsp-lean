import DirectedMoments

/-!
The two conditional rows use the same scale of ten.
The negative condition takes the difference from six.
For equal terminal colors, the cut bound is two times the conditional mass.
For different colors, the proof uses a different bound.
-/

namespace DirectedGap

variable {r : ℕ} {I E : Type}

/-- Ten times a coefficient for the selected condition. -/
def cap (neg : Bool) (a : ℕ) : ℕ := if neg then 6-a else a

def quota (neg : Bool) : ℕ := if neg then 4 else 6

/-- The signed flow from the left end to the right end. -/
def due (neg : Bool) (d : E → Option Bool) : Index E → ℤ
  | .localArc e => match d e with
    | none => 0
    | some b => if neg = b then 2 else -2
  | .outside t f =>
    (cap neg (boundary t f (some false)) : ℤ) - cap neg (boundary t f (some true))

/-- A lower bound for cuts with different colors at the two ends. -/
def charge (neg : Bool) (d : E → Option Bool) : Index E → ℕ
  | .localArc e => if (d e).isSome then (if neg then 2 else 6) else 4
  | .outside t f =>
    cap neg (boundary t f (some false)) + cap neg (boundary t f (some true))

/-- A lower bound on a single entry in the given row. -/
def single (neg : Bool) : Pattern I → Bool → ℕ
  | .onArc b _, c => if b = c then (if neg then 0 else 4) else 2
  | .onPort _, _ => 2
  | .flat t f, c => cap neg (boundary t f (some c))

/-- A lower bound on the sum of two distinct entries in the given row. -/
def double (neg : Bool) : Pattern I → Bool → ℕ
  | .onArc b _, c => if b = c then (if neg then 2 else 8) else (if neg then 6 else 4)
  | .onPort _, _ => if neg then 4 else 6
  | .flat t f, c => 2 * cap neg (boundary t f (some c))

theorem charge_ge (neg : Bool) (d : E → Option Bool) (q : Index E) :
    2 ≤ charge neg d q := by
  rcases q with e | ⟨t, _|b⟩
  · simp only [charge]
    split_ifs <;> decide
  · cases neg <;> cases t <;> simp only [charge] <;> decide
  · cases neg <;> cases t <;> cases b <;> simp only [charge] <;> decide

theorem double_ge (neg : Bool) (P : Pattern I) :
    2 * quota neg ≤ double neg P false + double neg P true := by
  rcases P with ⟨b,j⟩ | j | ⟨t,_|b⟩
  · cases b <;> cases neg <;> simp [double,quota]
  · cases neg <;> simp [double,quota]
  · cases t <;> cases neg <;> simp only [double] <;> decide
  · cases t <;> cases b <;> cases neg <;> simp only [double] <;> decide

variable [DecidableEq I]

theorem single_le (neg : Bool) (P : Pattern I) (c : Bool) (j : I) :
    single neg P c ≤ cap neg (P.entry c j) := by
  rcases P with ⟨b,k⟩ | k | ⟨t,f⟩
  · cases neg <;> simp only [single,Pattern.entry,cap] <;> split_ifs <;> decide
  · cases neg <;> simp only [single,Pattern.entry,cap] <;> split_ifs <;> decide
  · exact le_rfl

theorem double_le (neg : Bool) (P : Pattern I) (c : Bool) (j k : I) (hjk : j ≠ k) :
    double neg P c ≤ cap neg (P.entry c j) + cap neg (P.entry c k) := by
  rcases P with ⟨b,i⟩ | i | ⟨t,f⟩
  · cases neg <;> simp only [double,Pattern.entry,cap] <;> split_ifs <;>
      first | decide | exact (hjk (by subst_vars; rfl)).elim
  · cases neg <;> simp only [double,Pattern.entry,cap] <;> split_ifs <;>
      first | decide | exact (hjk (by subst_vars; rfl)).elim
  · simp [double,Pattern.entry,two_mul]

theorem base_charge (neg : Bool) (q : Index (Step r)) :
    charge neg (direction r 0) q ≤
      single neg (basePattern q) false + single neg (basePattern q) true := by
  rcases q with ⟨b,j⟩ | ⟨t,f⟩
  · cases neg <;> cases b <;> simp [charge,direction,basePattern,single]
  · exact le_rfl

omit [DecidableEq I] in
theorem pattern_charge (neg : Bool) (p : Fin r → Bool → I)
    (d : E → Option Bool) (q : Index (Layer r I E)) :
    charge neg direct q ≤
      single neg (pattern p d q) false + single neg (pattern p d q) true := by
  rcases q with (⟨b,j⟩ | ⟨i,e⟩) | ⟨t,f⟩
  · cases neg <;> cases b <;> simp [charge,direct,pattern,single]
  · cases h : d e <;> cases neg <;> simp [charge,direct,pattern,h,single,cap,boundary]
  · exact le_rfl

theorem base_difference (neg : Bool) (q : Index (Step r)) (j : Fin (r+1)) :
    (cap neg ((basePattern q).entry false j) : ℤ) -
      cap neg ((basePattern q).entry true j) = due neg (direction r 0) q := by
  rcases q with ⟨b,k⟩ | ⟨t,f⟩
  · cases neg <;> cases b <;> by_cases h : k = j <;>
      simp [due,direction,basePattern,Pattern.entry,cap,h]
  · rfl

theorem pattern_difference (neg : Bool) (p : Fin r → Bool → I)
    (d : E → Option Bool) (q : Index (Layer r I E)) (j : I) :
    (cap neg ((pattern p d q).entry false j) : ℤ) -
      cap neg ((pattern p d q).entry true j) = due neg direct q := by
  rcases q with (⟨b,k⟩ | ⟨i,e⟩) | ⟨t,f⟩
  · cases neg <;> cases b <;> by_cases h : k = j <;>
      simp [due,direct,pattern,Pattern.entry,cap,h]
  · cases h : d e <;> simp [due,direct,pattern,Pattern.entry,h,boundary]
  · rfl

end DirectedGap
