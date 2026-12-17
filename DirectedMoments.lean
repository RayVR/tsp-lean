import DirectedNetwork

/-!
The first moments on all network arcs are six tenths.
The entries below are ten times the second moments.
The row index can refer to this block, an ancestor, or a different subtree.
Only arcs of a child's top level have a port on the parent row.
-/

namespace DirectedGap

variable {r : ℕ} {I E : Type}

abbrev Layer (r : ℕ) (I E : Type) := (Bool × I) ⊕ (Fin r × E)

/-- An external index has a contact type and an optional row.
The first bit is `true` for a different subtree. -/
inductive Index (E : Type) where
  | localArc (e : E)
  | outside (peer : Bool) (face : Option Bool)

/-- A selected arc, a selected port, or two constant rows. -/
inductive Pattern (I : Type) where
  | onArc (b : Bool) (j : I)
  | onPort (j : I)
  | flat (peer : Bool) (face : Option Bool)

/-- The parent slot is on the right for row `false` and on the left for row `true`. -/
def slot (i : Fin r) (b : Bool) : Fin (r+1) :=
  if b then i.castSucc else i.succ

/-- The root uses cyclic slot indices. -/
def cyclic [NeZero r] (i : Fin r) (b : Bool) : Fin r :=
  if b then i-1 else i

/-- Only the direction of a top arc matters to a different block. -/
def direct : Layer r I E → Option Bool
  | .inl (b,_) => some b
  | .inr _ => none

def direction (r : ℕ) : (k : ℕ) → Wire r k → Option Bool
  | 0 => fun e => some e.1
  | _+1 => direct

/-- The two rows attach to different slots. At a fixed direction the slot gives the child. -/
structure Ports (p : Fin r → Bool → I) : Prop where
  apart : ∀ i, p i false ≠ p i true
  unique : ∀ b, Function.Injective (fun i => p i b)

theorem slot_ports (r : ℕ) : Ports (r := r) slot := by
  constructor
  · intro i he
    have h := congrArg Fin.val he
    simp [slot] at h
  · rintro (_|_) i j h <;> simpa [slot] using h

theorem cyclic_ports [NeZero r] (hr : 6 ≤ r) : Ports (r := r) cyclic := by
  constructor
  · intro i he
    have h : i = i-1 := he
    have h₁ : (1 : Fin r) = 0 := (sub_eq_self.mp h.symm)
    have := congrArg Fin.val h₁
    simp at this
    omega
  · rintro (_|_) i j h <;> simpa [cyclic] using h

variable [DecidableEq I]

/-- The affected row of a child, if the given slot touches that child. -/
def face (p : Fin r → Bool → I) (i : Fin r) (j : I) : Option Bool :=
  if p i false = j then some false else if p i true = j then some true else none

theorem face_iff {p : Fin r → Bool → I} (hp : Ports p) (i : Fin r) (j : I) (b : Bool) :
    face p i j = some b ↔ p i b = j := by
  cases b
  · simp [face]
  · by_cases h : p i false = j
    · subst j
      simp [face,(hp.apart i).symm]
    · simp [face,h]

/-- Default pair weights between different levels or different children. -/
def boundary (peer : Bool) (face d : Option Bool) : ℕ :=
  if face.isSome && face == d then if peer then 5 else 2
  else if peer then 3 else 4

/-- A diagonal entry is six. The opposite row at a different slot has value two. -/
def Pattern.entry : Pattern I → Bool → I → ℕ
  | .onArc b j, c, k => if b = c then (if j = k then 6 else 4) else (if j = k then 4 else 2)
  | .onPort j, _, k => if j = k then 2 else 4
  | .flat t f, c, _ => boundary t f (some c)

/-- The top rows see only the port of a selected child arc. -/
def pattern (p : Fin r → Bool → I) (d : E → Option Bool) :
    Index (Layer r I E) → Pattern I
  | .localArc (.inl (b,j)) => .onArc b j
  | .localArc (.inr (i,e)) =>
    match d e with
    | some b => .onPort (p i b)
    | none => .flat false none
  | .outside t f => .flat t f

/-- Each child receives the local arc or external contact data. -/
def child (p : Fin r → Bool → I) (d : E → Option Bool) :
    Index (Layer r I E) → Fin r → Index E
  | .localArc (.inl (_,j)), i => .outside false (face p i j)
  | .localArc (.inr (j,e)), i =>
    if j = i then .localArc e else .outside true ((d e).bind (fun b => face p i (p j b)))
  | .outside t _, _ => .outside t none

def basePattern : Index (Step r) → Pattern (Fin (r+1))
  | .localArc (b,j) => .onArc b j
  | .outside t f => .flat t f

/-- One more level of the second moment matrix. -/
def liftRow (p : Fin r → Bool → I) (d : E → Option Bool) (row : Index E → E → ℕ)
    (q : Index (Layer r I E)) : Layer r I E → ℕ
  | .inl (b,j) => (pattern p d q).entry b j
  | .inr (i,f) => row (child p d q i) f

def entry (r : ℕ) : (k : ℕ) → Index (Wire r k) → Wire r k → ℕ
  | 0 => fun q e => (basePattern q).entry e.1 e.2
  | k+1 => liftRow slot (direction r k) (entry r k)

/-- The two cyclic rows complete the protection matrix. -/
def moment (r k : ℕ) [NeZero r] (e : Arc r k) : Arc r k → ℕ :=
  liftRow cyclic (direction r k) (entry r k) (.localArc e)

end DirectedGap
