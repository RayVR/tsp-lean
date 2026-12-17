import TurnWeights

/-!
# A chain of clique trees

Each handle has three vertices. One tooth goes to a leaf.
The other two teeth connect this handle to its neighbors or to the boundary.
Each tooth has one vertex in no handle.
-/

namespace CliqueChain
open Finset FractionalCuts CutObjectives
noncomputable section

/-- The teeth at the leaves and along the chain. -/
abbrev Tooth (h : ℕ) := Fin h ⊕ Fin (h + 1)

/-- Each vertex is in a handle or in no handle. -/
abbrev City (h : ℕ) := (Fin h × Fin 3) ⊕ Tooth h

variable {h : ℕ}

/-- The three teeth of a handle, in order from left to right. -/
def port (i : Fin h) (a : Fin 3) : Tooth h :=
  if a = 0 then .inr i.castSucc else if a = 1 then .inl i else .inr i.succ

/-- Each vertex belongs to one tooth. -/
def label : City h → Tooth h
  | .inl (i,a) => port i a
  | .inr t => t

/-- The handle at position i. -/
def handle (i : Fin h) : Finset (City h) :=
  univ.image fun a : Fin 3 => Sum.inl (i,a)

/-- The vertices of a tooth. -/
def tooth (t : Tooth h) : Finset (City h) :=
  univ.filter (fun v => label v = t)

/-- The leaves. Each one meets a single handle for positive h. -/
def leaves (h : ℕ) : Finset (Tooth h) :=
  insert (.inr 0) (insert (.inr (Fin.last h)) (univ.image Sum.inl))

/-- The complete graph on the leaves has degree one. -/
def outer (j k : Tooth h) : ℝ :=
  if j ∈ leaves h ∧ k ∈ leaves h ∧ j ≠ k then 1 / ((h : ℝ) + 1) else 0

/-- Use half edges on each triangle and a unit edge at each port. -/
def point : City h → City h → ℝ
  | .inl (i,a), .inl (j,b) => if i = j ∧ a ≠ b then 1 / 2 else 0
  | .inl (i,a), .inr t => if port i a = t then 1 else 0
  | .inr t, .inl (i,a) => if port i a = t then 1 else 0
  | .inr t, .inr u => outer t u

/-- Sum all handle and tooth indicators. -/
def price (u v : City h) : ℝ :=
  (∑ i, delta (handle i) u v) + ∑ j, delta (tooth j) u v

end
end CliqueChain
