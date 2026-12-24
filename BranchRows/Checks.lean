import BranchRows.Base

/-!
# Generic block-row tables

One checker tests the two sizes of local tables. It verifies colors,
repairs and paths to the specified vertex.
-/

namespace RailBridge.Branch.Generic
open Finset Paired
open scoped Classical
noncomputable section

/-- A layout maps a finite menu to certificate rows. -/
structure Layout (I : Type) [Fintype I] where
  scale : ℕ
  scale_pos : 0 < scale
  card_eq : Fintype.card I = 12 * scale
  stub : I → Hub → Bool
  row : I → Fin (12 * scale)
  row_injective : Function.Injective row
  tally : (I → Bool) → ℕ
  tally_eq : ∀ f, tally f = ∑ i, (f i).toNat

def menuIndex (m : Menu) : Fin 12 :=
  ⟨4*m.1.val + 2*m.2.1.toNat + m.2.2.toNat,by
    rcases m with ⟨i, _|_, _|_⟩ <;> simp <;> omega⟩

def menuTally (f : Menu → Bool) : ℕ :=
  let sumAt := fun i => (f (i,false,false)).toNat + (f (i,false,true)).toNat +
    (f (i,true,false)).toNat + (f (i,true,true)).toNat
  sumAt 0 + sumAt 1 + sumAt 2

theorem menuTally_eq (f : Menu → Bool) : menuTally f = ∑ m, (f m).toNat := by
  simp only [menuTally,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool]
  omega

private theorem menuIndex_injective : Function.Injective menuIndex := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
  apply Prod.ext
  · apply Fin.ext
    have hv := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [menuIndex] at hv ⊢ <;> omega
  · apply Prod.ext <;> have hv := congrArg Fin.val h
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [menuIndex] at hv ⊢ <;> omega
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [menuIndex] at hv ⊢ <;> omega

/-- The twelve-row layout for a paired cubic base. -/
def pairedLayout (t : Bool) : Layout Menu where
  scale := 1
  scale_pos := by decide
  card_eq := by decide
  stub m v := socketBit m (sockets t v).1 (sockets t v).2
  row := menuIndex
  row_injective := menuIndex_injective
  tally := menuTally
  tally_eq := menuTally_eq

/-- Colors and repairs for one generic menu. -/
structure TableInk (I : Type) where
  bit : I → Cell → Bool
  fix : I → Cell → Bool
  leadFix : I → Hub → Bool

def TableInk.starBits {I : Type} [Fintype I] (L : Layout I)
    (R : TableInk I) (m : I) (v : Hub) : Fin 4 → Bool :=
  Fin.cases (L.stub m v) (fun j => R.bit m (cellAt v j))

/-- Both colors connect the block without external edges. -/
def Across {I : Type} [Fintype I] (_L : Layout I) (R : TableInk I) : Prop :=
  ∀ m c (f : Hub → Bool),
    (∀ a, R.bit m a = c ∨ R.fix m a = true →
      f (corners a).1 = f (corners a).2) →
    ∀ v w, f v = f w

/-- The exterior has one label after contraction. -/
def ToExterior {I : Type} [Fintype I] (L : Layout I) (R : TableInk I)
    (r : Hub) : Prop :=
  ∀ m c (f : Hub → Bool) (out : Bool),
    (∀ a, (corners a).1 ≠ r → (corners a).2 ≠ r →
      R.bit m a = c ∨ R.fix m a = true →
        f (corners a).1 = f (corners a).2) →
    (∀ v, v ≠ r → L.stub m v = c ∨ R.leadFix m v = true → f v = out) →
    ∀ v, v ≠ r → f v = out

def hubIndex (v : Hub) : ℕ := 3 * v.1.toNat + v.2.val

def startAt (r : Option Hub) : Hub := r.getD (false,0)

private def digit (p : ℕ) (v : Hub) : ℕ := p / 64 ^ hubIndex v % 64
private def height (p : ℕ) (v : Hub) : ℕ := digit p v / 6
private def parent (p : ℕ) (v : Hub) : Hub :=
  (decide (3 ≤ digit p v % 6), ⟨digit p v % 3, Nat.mod_lt _ (by decide)⟩)

def routeStep {I : Type} [Fintype I] (L : Layout I) (R : TableInk I)
    (r : Option Hub) (m : I) (c : Bool) (v w : Hub) : Bool :=
  if some w = r then decide (L.stub m v = c) || R.leadFix m v
  else (v.1 ^^ w.1) &&
    (decide (R.bit m (cellAt v w.2) = c) || R.fix m (cellAt v w.2))

def passesRoute {I : Type} [Fintype I] (L : Layout I) (R : TableInk I)
    (r : Option Hub) (m : I) (c : Bool) (p : ℕ) : Prop :=
  ∀ v : Hub, v ≠ startAt r →
    height p (parent p v) < height p v ∧ routeStep L R r m c v (parent p v)

instance {I : Type} [Fintype I] (L : Layout I) (R : TableInk I)
    (r : Option Hub) (m : I) (c : Bool) (p : ℕ) :
    Decidable (passesRoute L R r m c p) := by
  unfold passesRoute
  infer_instance

private theorem passesRoute.equal {I : Type} [Fintype I]
    {L : Layout I} {R : TableInk I} {r : Option Hub} {m : I} {c : Bool} {p : ℕ}
    (h : passesRoute L R r m c p) (f : Hub → Bool)
    (hs : ∀ v w, v ≠ startAt r → routeStep L R r m c v w → f v = f w)
    (v : Hub) : f v = f (startAt r) := by
  induction v using (measure (height p)).wf.induction with
  | h v ih =>
    by_cases hv : v = startAt r
    · rw [hv]
    exact (hs v _ hv (h v hv).2).trans (ih _ (h v hv).1)

private theorem internal_equal {v w : Hub} (hd : (v.1 ^^ w.1) = true)
    (f : Hub → Bool)
    (h : f (corners (cellAt v w.2)).1 = f (corners (cellAt v w.2)).2) :
    f v = f w := by
  rcases v with ⟨_|_,i⟩ <;> rcases w with ⟨_|_,j⟩ <;>
    first | exact h | exact h.symm | contradiction

theorem routes_across {I : Type} [Fintype I]
    {L : Layout I} {R : TableInk I}
    (h : ∀ m c, ∃ p, passesRoute L R none m c p) : Across L R := by
  intro m c f hf v w
  obtain ⟨p,hp⟩ := h m c
  have heq (u : Hub) : f u = f (startAt none) := by
    apply hp.equal
    intro a b _ hab
    simp only [routeStep,reduceCtorEq,↓reduceIte,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at hab
    exact internal_equal hab.1 f (hf _ hab.2)
  exact (heq v).trans (heq w).symm

theorem routes_exterior {I : Type} [Fintype I]
    {L : Layout I} {R : TableInk I} {u : Hub}
    (h : ∀ m c, ∃ p, passesRoute L R (some u) m c p) : ToExterior L R u := by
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
    simp only [routeStep,Option.some.injEq,hb,↓reduceIte,Bool.and_eq_true,Bool.or_eq_true,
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

abbrev Sheet {I : Type} [Fintype I] (L : Layout I) := Fin (12 * L.scale) → ℕ

private def offset (a : Cell) := 3 * a.1.val + a.2.val

def decode {I : Type} [Fintype I] (L : Layout I) (a : Sheet L) : TableInk I where
  bit m e := (a (L.row m)).testBit (offset e)
  fix m e := (a (L.row m)).testBit (9 + offset e)
  leadFix m v := (a (L.row m)).testBit (18 + hubIndex v)

def routeCode {I : Type} [Fintype I] (L : Layout I) (a : Sheet L)
    (m : I) (c : Bool) : ℕ :=
  a (L.row m) / 2 ^ (24 + 36 * c.toNat) % 2 ^ 36

def uses {I : Type} [Fintype I] (L : Layout I) (R : TableInk I)
    (v : Hub) (j : Fin 3) : ℕ :=
  L.tally fun m => decide (L.stub m v = R.bit m (cellAt v j))

def roots {I : Type} [Fintype I] (L : Layout I) (R : TableInk I)
    (v : Hub) (j : Fin 4) : ℕ :=
  L.tally fun m => decide (cutState (R.starBits L m v) = j)

def checkAt {I : Type} [Fintype I] (L : Layout I) (R : TableInk I)
    (r : Option Hub) (s : Fin 4) (marks : Hub → Option (Fin 3)) (v : Hub) : Prop :=
  if some v = r then ∀ j, roots L R v j = if j = s then 0 else 4 * L.scale
  else ∀ j, 4 * L.scale ≤ uses L R v j ∧
    (marks v = some j ∨ marks v = none → uses L R v j = 4 * L.scale)

instance {I : Type} [Fintype I] [DecidableEq I] (L : Layout I)
    (R : TableInk I) (r : Option Hub) (s : Fin 4)
    (marks : Hub → Option (Fin 3)) (v : Hub) :
    Decidable (checkAt L R r s marks v) := by
  unfold checkAt roots uses
  infer_instance

def checks {I : Type} [Fintype I] [DecidableEq I] (L : Layout I)
    (r : Option Hub) (s : Fin 4) (marks : Hub → Option (Fin 3))
    (a : Sheet L) : Prop :=
  (∀ m v, Even (∑ j, ((decode L a).starBits L m v j).toNat)) ∧
  (∀ m c, passesRoute L (decode L a) r m c (routeCode L a m c)) ∧
  (∀ e, L.tally (fun m => (decode L a).fix m e) ≤ 2 * L.scale) ∧
  (∀ v, L.tally (fun m => (decode L a).leadFix m v) ≤ 2 * L.scale) ∧
  ∀ v, checkAt L (decode L a) r s marks v

instance {I : Type} [Fintype I] [DecidableEq I] (L : Layout I)
    (r : Option Hub) (s : Fin 4) (marks : Hub → Option (Fin 3))
    (a : Sheet L) : Decidable (checks L r s marks a) := by
  unfold checks
  infer_instance

def Offers {I : Type} [Fintype I] [DecidableEq I] (L : Layout I)
    (r : Option Hub) (s : Fin 4) : Prop :=
  ∀ mark : Hub → Fin 3, ∃ a, checks L r s (some ∘ mark) a

def focus (v w : Hub) (i j : Fin 3) (x : Hub) : Option (Fin 3) :=
  if x = v then some i else if x = w then some j else none

/-- Two focused positions determine all prescribed splits. -/
theorem focus_offers {I : Type} [Fintype I] [DecidableEq I]
    {L : Layout I} {r : Option Hub} {s : Fin 4} (v w : Hub)
    (a : Fin 3 → Fin 3 → Sheet L)
    (h : ∀ i j, checks L r s (focus v w i j) (a i j)) : Offers L r s := by
  intro mark
  obtain ⟨he,hp,hf,hl,hq⟩ := h (mark v) (mark w)
  refine ⟨a (mark v) (mark w),he,hp,hf,hl,?_⟩
  intro x
  specialize hq x
  unfold checkAt at hq ⊢
  split
  next hx => simpa [hx] using hq
  next hx =>
    rw [if_neg hx] at hq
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

#print axioms focus_offers
end
end RailBridge.Branch.Generic
