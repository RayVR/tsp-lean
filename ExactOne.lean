import RegularXor

/-!
# Four exact-one clauses for a parity equation

Choose one of the four triples with the specified parity.
The first clause selects the triple. Three clauses equate its bits with the three input variables.
Each occurrence has its own position on a variable path.
-/

namespace XorTour
open XorExpansion

abbrev Pair := Bool × Bool
abbrev Block (n : ℕ) := Var n ⊕ (Eqn n × Pair)
abbrev Cell (n : ℕ) := Block n × Fin 16
abbrev Clause (n : ℕ) := Eqn n × Option (Fin 3)

variable {n : ℕ}

/-- The first two bits and the parity give the last bit. -/
def bit (b : Bool) (p : Pair) (t : Fin 3) : Bool :=
  if t = 0 then p.1 else if t = 1 then p.2 else p.1 ^^ p.2 ^^ b

theorem parity_bit (b : Bool) (p : Pair) :
    (bit b p 0 ^^ bit b p 1 ^^ bit b p 2) = b := by
  rcases p with ⟨(_|_),(_|_)⟩ <;> cases b <;> decide

variable (P : Ports n) (b : Eqn n → Bool)

def parity (x : Var n → Bool) (i : Eqn n) : Bool :=
  x (port P i 0) ^^ x (port P i 1) ^^ x (port P i 2)

def label : Option (Fin 3) → Fin 16
  | none => 0
  | some t => ⟨t.val+1,by omega⟩

private theorem label_injective : Function.Injective label := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

def compatible (s : Bool) (p : Pair) : Option (Fin 3) → Prop
  | none => True
  | some t => bit s p t = true

/-- An input occurs with negative sign. All selectors occur with positive sign. -/
def Attach (w : Cell n) (q : Clause n) : Prop :=
  match w.1 with
  | .inl v => ∃ t, q.2 = some t ∧ v = port P q.1 t ∧ w.2 = q.1.1
  | .inr (i,p) => i = q.1 ∧ w.2 = label q.2 ∧ compatible (b i) p q.2

theorem unique_attach {w : Cell n} {q q' : Clause n}
    (h : Attach P b w q) (h' : Attach P b w q') : q = q' := by
  rcases w with ⟨v|⟨i,p⟩,j⟩
  · obtain ⟨t,ht,rfl,hj⟩ := h
    obtain ⟨u,hu,hv,hj'⟩ := h'
    change port P q.1 t = port P q'.1 u at hv
    have htu : t = u := congrArg Prod.fst hv
    subst u
    have h₁ : q.1.1 = q'.1.1 := hj.symm.trans hj'
    have h₂ : P (t,q.1.1) q.1.2 = P (t,q'.1.1) q'.1.2 := congrArg Prod.snd hv
    rw [h₁] at h₂
    exact Prod.ext (Prod.ext h₁ ((P _).injective h₂)) (ht.trans hu.symm)
  · obtain ⟨hi,hj,_⟩ := h
    obtain ⟨hi',hj',_⟩ := h'
    exact Prod.ext (hi.symm.trans hi') (label_injective (hj.symm.trans hj'))

def inputs (s : Block n → Bool) (v : Var n) : Bool := !(s (.inl v))

def exactClause (s : Block n → Bool) (q : Clause n) : Prop :=
  ∃! w : Cell n, Attach P b w q ∧ s w.1 = true

/-- Each equation with four correct clauses has the required parity. -/
theorem parity_of_exact (s : Block n → Bool) (i : Eqn n)
    (h : ∀ q, exactClause P b s (i,q)) :
    parity P (inputs s) i = b i := by
  obtain ⟨⟨v|⟨j,p⟩,a⟩,⟨ha,hs⟩,hu⟩ := h none
  · simp [Attach] at ha
  obtain ⟨rfl,rfl,_⟩ := ha
  change s (.inr (j,p)) = true at hs
  have he (t : Fin 3) : inputs s (port P j t) = bit (b j) p t := by
    obtain ⟨w,hw,hw'⟩ := h (some t)
    cases hbit : bit (b j) p t with
    | true =>
      have hh : Attach P b (.inr (j,p),label (some t)) (j,some t) :=
        ⟨rfl,rfl,hbit⟩
      have hv : s (.inl (port P j t)) ≠ true := by
        intro htrue
        have ha := hw' (.inl (port P j t),j.1) ⟨⟨t,rfl,rfl,rfl⟩,htrue⟩
        have hb := ha.trans (hw' _ ⟨hh,hs⟩).symm
        cases hb
      simpa [inputs] using hv
    | false =>
      rcases w with ⟨v|⟨k,u⟩,l⟩
      · obtain ⟨⟨r,hq,rfl,_⟩,hval⟩ := hw
        cases Option.some.inj hq
        simp [inputs,show s (.inl (port P j t)) = true from hval]
      · obtain ⟨⟨hkj,_,hcompat⟩,hval⟩ := hw
        change k = j at hkj
        subst k
        have huni := hu (.inr (j,u),label none) ⟨⟨rfl,rfl,trivial⟩,hval⟩
        have hup : u = p := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst huni))
        subst u
        exact absurd (show bit (b j) p t = true from hcompat) (by simp [hbit])
  rw [parity,he,he,he,parity_bit]

def chosen (x : Var n → Bool) (i : Eqn n) : Pair :=
  (x (port P i 0),x (port P i 1))

/-- Each path direction is the truth value of its literal. -/
def direction (x : Var n → Bool) : Block n → Bool
  | .inl v => !(x v)
  | .inr (i,p) => decide (p = chosen P x i)

/-- Each clause has one position even for assignments that violate its equation. -/
def place (x : Var n → Bool) (q : Clause n) : Cell n :=
  let i := q.1
  let p := chosen P x i
  match q.2 with
  | none => (.inr (i,p),label none)
  | some t => if bit (b i) p t then (.inr (i,p),label (some t)) else (.inl (port P i t),i.1)

theorem place_attach (x : Var n → Bool) (q : Clause n) : Attach P b (place P b x q) q := by
  rcases q with ⟨i,_|t⟩
  · exact ⟨rfl,rfl,trivial⟩
  · cases h : bit (b i) (chosen P x i) t <;> simp [place,Attach,h,compatible]

theorem place_inj (x : Var n → Bool) : Function.Injective (place P b x) := by
  intro q q' h
  exact unique_attach P b (place_attach P b x q) (h.symm ▸ place_attach P b x q')

theorem chosen_bit (x : Var n → Bool) (i : Eqn n) (he : parity P x i = b i) (t : Fin 3) :
    bit (b i) (chosen P x i) t = x (port P i t) := by
  rw [← he]
  fin_cases t
  · rfl
  · rfl
  · change bit (parity P x i) (chosen P x i) 2 = x (port P i 2)
    simp only [bit,chosen,parity]
    generalize x (port P i 0) = a
    generalize x (port P i 1) = z
    generalize x (port P i 2) = w
    cases a <;> cases z <;> cases w <;> decide

/-- On a correct row, each active occurrence has the unique position of its clause. -/
theorem active_iff_place (x : Var n → Bool) {w : Cell n} {q : Clause n}
    (h : Attach P b w q) (he : parity P x q.1 = b q.1) :
    direction P x w.1 = true ↔ place P b x q = w := by
  rcases q with ⟨i,_|t⟩ <;> rcases w with ⟨v|⟨j,p⟩,a⟩ <;> simp [Attach,compatible] at h
  · obtain ⟨rfl,rfl⟩ := h
    simp [direction,place,eq_comm]
  · obtain ⟨rfl,rfl⟩ := h
    simp [direction,place,chosen_bit P b x i he t]
  · obtain ⟨rfl,rfl,hbit⟩ := h
    by_cases hp : p = chosen P x j
    · subst p
      simp [direction,place,hbit]
    · simp [direction,place,hp,Ne.symm hp]
      split <;> simp [Ne.symm hp]

#print axioms parity_of_exact
#print axioms active_iff_place

end XorTour
