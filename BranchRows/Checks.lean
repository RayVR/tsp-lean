import BranchRows.Blocks

/-!
# Paths in a block after contraction of the exterior

With a root, its position represents the contracted exterior.
The test checks a parent of smaller height at each other position.
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

def hubIndex (v : Hub) : ℕ := 3 * v.1.toNat + v.2.val

def startAt (r : Option Hub) : Hub := r.getD (false,0)

/-- A digit carries the parent index and the height of the vertex. -/
private def digit (p : ℕ) (v : Hub) : ℕ := p / 64 ^ hubIndex v % 64
private def height (p : ℕ) (v : Hub) : ℕ := digit p v / 6
private def parent (p : ℕ) (v : Hub) : Hub :=
  (decide (3 ≤ digit p v % 6), ⟨digit p v % 3, Nat.mod_lt _ (by decide)⟩)

def routeStep (R : Ink) (t : Bool) (r : Option Hub) (m : Menu) (c : Bool)
    (v w : Hub) : Bool :=
  if some w = r then decide (stub t m v = c) || R.leadFix m v
  else (v.1 ^^ w.1) && (decide (R.bit m (cellAt v w.2) = c) || R.fix m (cellAt v w.2))

def passesRoute (R : Ink) (t : Bool) (r : Option Hub) (m : Menu) (c : Bool)
    (p : ℕ) : Prop :=
  ∀ v : Hub, v ≠ startAt r →
    height p (parent p v) < height p v ∧ routeStep R t r m c v (parent p v)

instance (R : Ink) (t : Bool) (r : Option Hub) (m : Menu) (c : Bool)
    (p : ℕ) : Decidable (passesRoute R t r m c p) := by
  unfold passesRoute
  infer_instance

variable {R : Ink} {t : Bool} {r : Option Hub}

private theorem passesRoute.equal {m : Menu} {c : Bool} {p : ℕ}
    (h : passesRoute R t r m c p) (f : Hub → Bool)
    (hs : ∀ v w, v ≠ startAt r → routeStep R t r m c v w → f v = f w) (v : Hub) :
    f v = f (startAt r) := by
  induction v using (measure (height p)).wf.induction with
  | h v ih =>
    by_cases hv : v = startAt r
    · rw [hv]
    exact (hs v _ hv (h v hv).2).trans (ih _ (h v hv).1)

private theorem internal_equal {v w : Hub} (hd : (v.1 ^^ w.1) = true)
    (f : Hub → Bool) (h : f (corners (cellAt v w.2)).1 = f (corners (cellAt v w.2)).2) :
    f v = f w := by
  rcases v with ⟨_|_,i⟩ <;> rcases w with ⟨_|_,j⟩ <;> first | exact h | exact h.symm | contradiction

theorem routes_across (h : ∀ m c, ∃ p, passesRoute R t none m c p) : Across R := by
  intro m c f hf v w
  obtain ⟨p,hp⟩ := h m c
  have heq (u : Hub) : f u = f (startAt none) := by
    apply hp.equal
    intro a b _ hab
    simp only [routeStep, reduceCtorEq, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hab
    exact internal_equal hab.1 f (hf _ hab.2)
  exact (heq v).trans (heq w).symm

theorem routes_exterior {u : Hub} (h : ∀ m c, ∃ p, passesRoute R t (some u) m c p) :
    ToExterior R t u := by
  intro m c f out hf ho v hv
  obtain ⟨p,hp⟩ := h m c
  let g (a : Hub) := if a = u then out else f a
  have hh : g v = g u := by
    apply hp.equal
    intro a b ha hab
    change a ≠ u at ha
    by_cases hb : b = u
    · simp [routeStep,hb] at hab
      simpa [g,ha,hb] using ho a ha hab
    simp only [routeStep, Option.some.injEq,hb,↓reduceIte,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at hab
    have hs : f a = f b := by
      apply internal_equal hab.1
      apply hf _ _ _ hab.2
      · rcases a with ⟨_|_,i⟩ <;> rcases b with ⟨_|_,j⟩ <;>
          first | exact ha | exact hb | simp at hab
      · rcases a with ⟨_|_,i⟩ <;> rcases b with ⟨_|_,j⟩ <;>
          first | exact ha | exact hb | simp at hab
    simpa [g,ha,hb] using hs
  simpa [g,hv] using hh

end
end RailBridge.Branch

/-!
# Checks on twelve rows of a block
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

abbrev Sheet := Fin 12 → ℕ

def menuIndex (m : Menu) : Fin 12 :=
  ⟨4*m.1.val + 2*m.2.1.toNat + m.2.2.toNat, by
    rcases m with ⟨i, _|_, _|_⟩ <;> simp <;> omega⟩

private def offset (a : Cell) := 3*a.1.val + a.2.val

/-- Bits 0 to 8 give the interior colors. Bits 9 to 23 give the repairs. -/
def decode (a : Sheet) : Ink where
  bit m e := (a (menuIndex m)).testBit (offset e)
  fix m e := (a (menuIndex m)).testBit (9 + offset e)
  leadFix m v := (a (menuIndex m)).testBit (18 + hubIndex v)

/-- Two certificates follow the colors and repairs. Each uses six base-64 digits. -/
def routeCode (a : Sheet) (m : Menu) (c : Bool) : ℕ :=
  a (menuIndex m) / 2 ^ (24 + 36 * c.toNat) % 2 ^ 36

def tally (f : Menu → Bool) : ℕ :=
  let sumAt := fun i => (f (i,false,false)).toNat + (f (i,false,true)).toNat +
    (f (i,true,false)).toNat + (f (i,true,true)).toNat
  sumAt 0 + sumAt 1 + sumAt 2

theorem tally_eq (f : Menu → Bool) : tally f = ∑ m, (f m).toNat := by
  simp only [tally, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  omega

def uses (R : Ink) (t : Bool) (v : Hub) (j : Fin 3) : ℕ :=
  tally fun m => decide (stub t m v = R.bit m (cellAt v j))

def roots (R : Ink) (t : Bool) (v : Hub) (j : Fin 4) : ℕ :=
  tally fun m => decide (cutState (R.starBits t m v) = j)

def checkAt (R : Ink) (t : Bool) (r : Option Hub) (s : Fin 4)
    (marks : Hub → Option (Fin 3)) (v : Hub) : Prop :=
  if some v = r then ∀ j, roots R t v j = if j = s then 0 else 4
  else ∀ j, 4 ≤ uses R t v j ∧
    (marks v = some j ∨ marks v = none → uses R t v j = 4)

instance (R : Ink) (t : Bool) (r : Option Hub) (s : Fin 4)
    (marks : Hub → Option (Fin 3)) (v : Hub) : Decidable (checkAt R t r s marks v) := by
  unfold checkAt
  infer_instance

def checks (t : Bool) (r : Option Hub) (s : Fin 4)
    (marks : Hub → Option (Fin 3)) (a : Sheet) : Prop :=
  (∀ m v, Even (∑ j, ((decode a).starBits t m v j).toNat)) ∧
  (∀ m c, passesRoute (decode a) t r m c (routeCode a m c)) ∧
  (∀ e, tally (fun m => (decode a).fix m e) ≤ 2) ∧
  (∀ v, tally (fun m => (decode a).leadFix m v) ≤ 2) ∧
  (∀ v, checkAt (decode a) t r s marks v)

instance (t : Bool) (r : Option Hub) (s : Fin 4)
    (marks : Hub → Option (Fin 3)) (a : Sheet) : Decidable (checks t r s marks a) := by
  unfold checks
  infer_instance

/-- The prescribed split at each vertex comes from its signed price. -/
def Offers (t : Bool) (r : Option Hub) (s : Fin 4) : Prop :=
  ∀ mark : Hub → Fin 3, ∃ a, checks t r s (some ∘ mark) a

def focus (v w : Hub) (i j : Fin 3) (x : Hub) : Option (Fin 3) :=
  if x = v then some i else if x = w then some j else none

/-- The same sheet works for every split at each unmarked position. -/
theorem focus_offers {t : Bool} {r : Option Hub} {s : Fin 4} (v w : Hub)
    (a : Fin 3 → Fin 3 → Sheet) (h : ∀ i j, checks t r s (focus v w i j) (a i j)) :
    Offers t r s := by
  intro mark
  obtain ⟨he,hp,hf,hl,hq⟩ := h (mark v) (mark w)
  refine ⟨a (mark v) (mark w),he,hp,hf,hl,?_⟩
  intro x
  specialize hq x
  unfold checkAt at hq ⊢
  split
  next h => simpa [h] using hq
  next h =>
    rw [if_neg h] at hq
    intro j
    refine ⟨(hq j).1,fun hh => (hq j).2 ?_⟩
    have hj : mark x = j := by simpa using hh
    rw [← hj]
    unfold focus
    split
    next h => left; rw [h]
    next =>
      split
      next h => left; rw [h]
      next => exact Or.inr rfl

end
end RailBridge.Branch
