import DirectedBase

/-!
The Charikar, Goemans and Karloff network has two rows at each level.
A block has a source, a sink and an interior. Its two rows go in opposite directions.
At the root each row is a directed cycle.
The parameter `k` counts the levels above a bidirected path in a root child.
The full network has `k + 2` levels.
-/

namespace DirectedGap

abbrev Ends (V : Type) := Bool ⊕ V
abbrev Children (r : ℕ) (V : Type) := Fin r × Ends V
abbrev Step (r : ℕ) := Bool × Fin (r+1)
abbrev RingStep (r : ℕ) := Bool × Fin r
abbrev Bundle (r : ℕ) (E : Type) := Step r ⊕ (Fin r × E)
abbrev TopBundle (r : ℕ) (E : Type) := RingStep r ⊕ (Fin r × E)

/-- The interior of a block. The first level has one vertex at each position. -/
def Inside (r : ℕ) : ℕ → Type
  | 0 => Fin r
  | k+1 => Children r (Inside r k)

instance insideFintype (r : ℕ) : (k : ℕ) → Fintype (Inside r k)
  | 0 => inferInstanceAs (Fintype (Fin r))
  | k+1 =>
    letI := insideFintype r k
    inferInstanceAs (Fintype (Children r (Inside r k)))

/-- Each arc belongs to one block and has one row and one position in that block. -/
def Wire (r : ℕ) : ℕ → Type
  | 0 => Step r
  | k+1 => Bundle r (Wire r k)

instance wireFintype (r : ℕ) : (k : ℕ) → Fintype (Wire r k)
  | 0 => inferInstanceAs (Fintype (Step r))
  | k+1 =>
    letI := wireFintype r k
    inferInstanceAs (Fintype (Bundle r (Wire r k)))

abbrev Vertex (r k : ℕ) := Children r (Inside r k)
abbrev Arc (r k : ℕ) := TopBundle r (Wire r k)

variable {V E : Type} {r : ℕ}

/-- The `false` row goes from left to right. The `true` row goes from right to left. -/
def orient (b : Bool) (s t : V) : V × V := if b then (t,s) else (s,t)

/-- Two directed paths share their left and right ends. -/
def rows (pin : Fin r → Bool → V) (e : Step r) : Ends V × Ends V :=
  let f : Fin r → Ends V := fun i => Sum.inr (pin i e.1)
  orient e.1 ((Fin.cons (Sum.inl false) f : Fin (r+1) → Ends V) e.2)
    ((Fin.snoc f (Sum.inl true) : Fin (r+1) → Ends V) e.2)

/-- Add the top two rows to the specified child networks. -/
def block (g : E → Ends V × Ends V) :
    Bundle r E → Ends (Children r V) × Ends (Children r V)
  | .inl e => rows (fun i b => (i,Sum.inl b)) e
  | .inr (i,e) => (.inr (i,(g e).1),.inr (i,(g e).2))

/-- The bottom level is a bidirected path. -/
def wiring (r : ℕ) : (k : ℕ) → Wire r k → Ends (Inside r k) × Ends (Inside r k)
  | 0 => rows (fun i _ => i)
  | k+1 => block (wiring r k)

/-- The two top rows form two cycles. -/
def ring [NeZero r] (g : E → Ends V × Ends V) :
    TopBundle r E → Children r V × Children r V
  | .inl (b,i) => orient b (i,.inl b) (i+1,.inl b)
  | .inr (i,e) => ((i,(g e).1),(i,(g e).2))

/-- The full network has no outer source or sink. -/
def network (r k : ℕ) [NeZero r] : Arc r k → Vertex r k × Vertex r k :=
  ring (wiring r k)

/-- An arc at height `j` costs `r^j`. -/
def weight (r : ℕ) : (k : ℕ) → Wire r k → ℕ
  | 0 => fun _ => 1
  | k+1 => Sum.elim (fun _ => r^(k+1)) (fun e => weight r k e.2)

/-- The two top cycles use arcs at height `k+1`. -/
def length (r k : ℕ) : Arc r k → ℕ :=
  Sum.elim (fun _ => r^(k+1)) (fun e => weight r k e.2)

theorem weight_pos (hr : 1 ≤ r) (k : ℕ) (e : Wire r k) : 1 ≤ weight r k e := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change Bundle r (Wire r k) at e
    rcases e with e | ⟨i,e⟩
    · exact Nat.one_le_pow _ _ hr
    · exact ih e

theorem length_pos (hr : 1 ≤ r) (k : ℕ) (e : Arc r k) : 1 ≤ length r k e := by
  rcases e with e | ⟨i,e⟩
  · exact Nat.one_le_pow _ _ hr
  · exact weight_pos hr k e

theorem weight_sum (r k : ℕ) :
    ∑ e, weight r k e = 2*(k+1)*(r+1)*r^k := by
  induction k with
  | zero =>
    change (∑ _ : Step r, (1:ℕ)) = _
    simp [Step]
  | succ k ih =>
    change (∑ e : Bundle r (Wire r k),
      Sum.elim (fun _ => r^(k+1)) (fun e : Fin r × Wire r k => weight r k e.2) e) = _
    rw [Fintype.sum_sum_type]
    simp [Fintype.sum_prod_type,ih,Step]
    ring

/-- A uniform upper bound on the sum of all arc weights. -/
theorem length_sum (r k : ℕ) :
    ∑ e, length r k e ≤ 2*(k+2)*(r+1)*r^(k+1) := by
  unfold length
  rw [Fintype.sum_sum_type]
  simp [Fintype.sum_prod_type,weight_sum,RingStep]
  ring_nf
  omega

#print axioms length_sum

end DirectedGap
