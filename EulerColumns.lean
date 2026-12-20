import VertexPrice
import SingleRotation

/-!
# Two visits to each vertex on an Euler circuit

The value at a visit is the color of the edge that arrives there.
Each column of `U` changes at the two visits to one vertex.
-/

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}

def Single (R : Equiv.Perm (V × Bool)) : Prop :=
  ∀ z : V × Bool → Bool, (∀ p, z p = z (R p)) → ∀ p q, z p = z q

def Columns (R : Equiv.Perm (V × Bool)) (U : V → V × Bool → ZMod 2) : Prop :=
  ∀ u p, U u (R p) - U u p = if p.1 = u then 1 else 0

def edge (R : Equiv.Perm (V × Bool)) (p : V × Bool) := (p.1, (R p).1)

def part (R : Equiv.Perm (V × Bool)) (x : V × Bool → ZMod 2) (b : ZMod 2) :
    Finset (V × Bool) := univ.filter fun p => x (R p) = b

def entry (U : V → V × Bool → ZMod 2) (v u : V) : ZMod 2 :=
  U u (v,false) - U u (v,true)

def code (U : V → V × Bool → ZMod 2) (D : Finset V) (p : V × Bool) : ZMod 2 :=
  ∑ u ∈ D, U u p

def reach (U : V → V × Bool → ZMod 2) (D : Finset V) : Finset V :=
  D ∪ univ.filter fun v => (∑ u ∈ D, entry U v u) ≠ 0

/-- The binary Laplacian of the induced graph has only constant functions in its kernel. -/
def Rigid (U : V → V × Bool → ZMod 2) (D : Finset V) : Prop :=
  ∀ f : V → ZMod 2, (∀ v ∈ D, (∑ u ∈ D, entry U v u * (f u - f v)) = 0) →
    ∀ v ∈ D, ∀ u ∈ D, f v = f u

end RailBridge.Chords

/-!
# Columns on one cycle

One cycle on `V × Bool` gives a map `U` that obeys `Columns R U`.
-/

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}

omit [DecidableEq V] in
private lemma sum_diff_perm (f : V × Bool → ZMod 2) :
    ∑ p : V × Bool, (f (R p) - f p) = 0 := by
  rw [sum_sub_distrib, Equiv.sum_comp R f, sub_self]

omit [DecidableEq V] in
private lemma at_eq_zero_of_sum_eq_zero (g : V × Bool → ZMod 2) (p0 : V × Bool)
    (hsum : ∑ p, g p = 0) (hne : ∀ p, p ≠ p0 → g p = 0) : g p0 = 0 := by
  rw [← hsum]
  exact (sum_eq_single p0 (fun p _ hp => hne p hp) (by simp)).symm

omit [Fintype V] [DecidableEq V] in
theorem Single.constant (hr : Single R) (g : V × Bool → ZMod 2)
    (hg : ∀ p, g (R p) - g p = 0) (p q : V × Bool) : g p = g q := by
  have h := hr (fun a => decide (g a = g q))
    (fun a => by simp only [sub_eq_zero.mp (hg a)]) p q
  simpa using h

private lemma sum_vertex_indicator (u : V) :
    ∑ p : V × Bool, (if p.1 = u then (1 : ZMod 2) else 0) = 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro v _
  rw [Fintype.sum_bool]
  split_ifs <;> decide

/-- One cycle on `V × Bool` gives a map `U` that obeys `Columns R U`. -/
theorem Single.columns [Nonempty V] (hr : Single R) : ∃ U, Columns R U := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  let p0 : V × Bool := (v0, false)
  let L : (V × Bool → ZMod 2) → (V × Bool → ZMod 2) :=
    fun b p => if p = p0 then b p else b (R p) - b p
  have hinj : Function.Injective L := by
    intro a b hab
    let d : V × Bool → ZMod 2 := fun p => a p - b p
    have hd0 : d p0 = 0 := by
      have h0 := congrFun hab p0
      simp only [L, ↓reduceIte] at h0
      exact sub_eq_zero.mpr h0
    have hdne : ∀ p, p ≠ p0 → d (R p) - d p = 0 := by
      intro p hp
      have hp' := congrFun hab p
      simp only [L, hp, ↓reduceIte] at hp'
      have : d (R p) - d p = (a (R p) - a p) - (b (R p) - b p) := by
        dsimp [d]
        ring
      rw [this, hp', sub_self]
    have hd_p0 : d (R p0) - d p0 = 0 :=
      at_eq_zero_of_sum_eq_zero (fun p => d (R p) - d p) p0 (sum_diff_perm (R := R) d) hdne
    have hinv : ∀ p, d (R p) - d p = 0 := by
      intro p
      by_cases hp : p = p0
      · simpa only [hp] using hd_p0
      · exact hdne p hp
    funext p
    have hdp : d p = 0 := (hr.constant d hinv p p0).trans hd0
    exact sub_eq_zero.mp hdp
  have hsurj : Function.Surjective L := Finite.surjective_of_injective hinj
  have hcol : ∀ u : V, ∃ b : V × Bool → ZMod 2,
      ∀ p, b (R p) - b p = if p.1 = u then 1 else 0 := by
    intro u
    let t : V × Bool → ZMod 2 := fun p => if p = p0 then 0 else if p.1 = u then 1 else 0
    obtain ⟨b, hb⟩ := hsurj t
    refine ⟨b, fun p => ?_⟩
    have hne : ∀ q, q ≠ p0 → (b (R q) - b q) - (if q.1 = u then 1 else 0) = 0 := by
      intro q hq
      have hq' := congrFun hb q
      simp only [L, t, hq, ↓reduceIte] at hq'
      exact sub_eq_zero.mpr hq'
    by_cases hp : p = p0
    · subst hp
      apply sub_eq_zero.mp
      apply at_eq_zero_of_sum_eq_zero
        (fun q => (b (R q) - b q) - (if q.1 = u then 1 else 0)) p0 _ hne
      rw [sum_sub_distrib, sum_diff_perm (R := R) b, sum_vertex_indicator u, sub_self]
    · exact sub_eq_zero.mp (hne p hp)
  choose f hf using hcol
  exact ⟨f, hf⟩

#print axioms Single.columns

end RailBridge.Chords

/-!
# Symmetry of the chord matrix

Each column of `U` changes at the two visits to one vertex.
The sum for all visits gives `entry U v u = entry U u v`.
-/

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}

private lemma sum_indicator (f : V × Bool → ZMod 2) (w : V) :
    (∑ p : V × Bool, f p * if p.1 = w then 1 else 0) = f (w, false) - f (w, true) := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool, add_comm, CharTwo.sub_eq_add]

theorem entry_symm (hU : Columns R U) (v u : V) : entry U v u = entry U u v := by
  have htele :
      (∑ p : V × Bool, (U u (R p) * U v (R p) - U u p * U v p)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp R (fun p => U u p * U v p), sub_self]
  have hexpand :
      (∑ p : V × Bool, (U u (R p) * U v (R p) - U u p * U v p)) =
      (∑ p : V × Bool, U u p * if p.1 = v then 1 else 0) +
      (∑ p : V × Bool, U v p * if p.1 = u then 1 else 0) +
      (∑ p : V × Bool,
        (if p.1 = u then (1 : ZMod 2) else 0) * (if p.1 = v then 1 else 0)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have hu : U u (R p) = (if p.1 = u then 1 else 0) + U u p := eq_add_of_sub_eq (hU u p)
    have hv : U v (R p) = (if p.1 = v then 1 else 0) + U v p := eq_add_of_sub_eq (hU v p)
    rw [hu, hv]
    ring
  have hdiag :
      (∑ p : V × Bool,
        (if p.1 = u then (1 : ZMod 2) else 0) * (if p.1 = v then 1 else 0)) = 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun x _ => ?_
    rw [Fintype.sum_bool]
    exact CharTwo.add_self_eq_zero _
  have hsum : entry U v u + entry U u v = 0 := by
    rw [entry, entry, ← sum_indicator (U u) v, ← sum_indicator (U v) u]
    rw [hexpand, hdiag, add_zero] at htele
    exact htele
  calc
    entry U v u = entry U v u + (entry U v u + entry U u v) := by rw [hsum, add_zero]
    _ = (entry U v u + entry U v u) + entry U u v := (add_assoc _ _ _).symm
    _ = entry U u v := by rw [CharTwo.add_self_eq_zero, zero_add]

#print axioms entry_symm

end RailBridge.Chords

/-!
# Even subgraphs from chord codes

Each chord code gives two color classes on the Euler circuit.
Each color gives an even subgraph.
-/

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}

private lemma zmod2_ite (a b y : ZMod 2) :
    (if a = b then y else 0) = (1 + a - b) * y := by
  revert a b y; decide

private lemma zmod2_pair (a c b : ZMod 2) :
    (1 + a - b) + (1 + c - b) = a - c := by
  revert a c b; decide

omit [Fintype V] in
theorem code_step (hU : Columns R U) (D : Finset V) (p : V × Bool) :
    code U D (R p) - code U D p = if p.1 ∈ D then 1 else 0 := by
  rw [code, code, ← sum_sub_distrib]
  trans ∑ u ∈ D, (if p.1 = u then (1 : ZMod 2) else 0)
  · exact sum_congr rfl fun u _ => hU u p
  · exact sum_ite_eq D p.1 fun _ => (1 : ZMod 2)

theorem code_even (hU : Columns R U) (D : Finset V) (b : ZMod 2) :
    EvenState (edge R) (part R (code U D) b) := by
  intro f
  change (∑ p ∈ univ.filter fun p => code U D (R p) = b, (f p.1 + f (R p).1)) = 0
  rw [sum_filter]
  calc
    (∑ p : V × Bool, if code U D (R p) = b then f p.1 + f (R p).1 else 0)
        = ∑ p : V × Bool, (1 + code U D (R p) - b) * (f p.1 + f (R p).1) :=
          sum_congr rfl fun p _ => zmod2_ite _ _ _
    _ = (∑ p : V × Bool, (1 + code U D (R p) - b) * f p.1) +
        (∑ p : V × Bool, (1 + code U D (R p) - b) * f (R p).1) := by
          simp_rw [mul_add, sum_add_distrib]
    _ = (∑ p : V × Bool, (1 + code U D (R p) - b) * f p.1) +
        (∑ p : V × Bool, (1 + code U D p - b) * f p.1) := by
          rw [Equiv.sum_comp R fun p => (1 + code U D p - b) * f p.1]
    _ = ∑ p : V × Bool, (code U D (R p) - code U D p) * f p.1 := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun p _ => ?_
          rw [← add_mul, zmod2_pair]
    _ = ∑ p : V × Bool, (if p.1 ∈ D then (1 : ZMod 2) else 0) * f p.1 :=
          sum_congr rfl fun p _ => by rw [code_step hU D p]
    _ = 0 := by
          rw [Fintype.sum_prod_type]
          exact sum_eq_zero fun v _ => by
            rw [Fintype.sum_bool, CharTwo.add_self_eq_zero]

#print axioms code_step
#print axioms code_even

end RailBridge.Chords

namespace RailBridge.Chords
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {U : V → V × Bool → ZMod 2}


/-- The two visits to a vertex have the same color change. -/
private theorem same_change {S : Finset (V × Bool)} (h : EvenState (edge R) S) (v : V) :
    let x := fun p => if R.symm p ∈ S then (1 : ZMod 2) else 0
    x (R (v,false)) - x (v,false) = x (R (v,true)) - x (v,true) := by
  let x := fun p => if R.symm p ∈ S then (1 : ZMod 2) else 0
  let f := fun u => if u = v then (1 : ZMod 2) else 0
  have ha : (∑ p, (x (R p) - x p) * f p.1) = 0 := by
    simp only [CharTwo.sub_eq_add, add_mul, sum_add_distrib]
    rw [← Equiv.sum_comp R (fun p => x p * f p.1), ← sum_add_distrib]
    simp only [← mul_add]
    simp only [x, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
      ← sum_filter, filter_univ_mem]
    exact h f
  rw [Fintype.sum_prod_type] at ha
  have hpair : x (R (v,true)) - x (v,true) + (x (R (v,false)) - x (v,false)) = 0 := by
    simpa [Fintype.sum_bool, f, sub_add_sub_comm] using ha
  exact Eq.symm (sub_eq_zero.mp (by simpa [CharTwo.sub_eq_add] using hpair :
      (x (R (v,true)) - x (v,true)) - (x (R (v,false)) - x (v,false)) = 0))

/-- The rule gives all even divisions with a choice of color. -/
theorem encode [Nonempty V] (hr : Single R) (hU : Columns R U)
    {S : Finset (V × Bool)} (h : EvenState (edge R) S) :
    ∃ (D : Finset V) (b : ZMod 2), S = part R (code U D) b := by
  let x := fun p => if R.symm p ∈ S then (1 : ZMod 2) else 0
  let D := univ.filter fun v => x (R (v,false)) - x (v,false) = 1
  obtain ⟨r⟩ := ‹Nonempty V›
  have ht (a : ZMod 2) : a = if a = 1 then 1 else 0 := by revert a; decide
  have hh (p) : x (R p) - x p = code U D (R p) - code U D p := by
    rw [code_step hU]
    rcases p with ⟨v, _ | _⟩
    · simpa [D] using ht (x (R (v,false)) - x (v,false))
    · have hy : x (R (v,false)) - x (v,false) = x (R (v,true)) - x (v,true) :=
        same_change h v
      simpa only [D, mem_filter, mem_univ, true_and, hy] using ht (x (R (v,true)) - x (v,true))
  let t := x (r,false) - code U D (r,false)
  have ha (p) : x p - code U D p = t := hr.constant (fun q => x q - code U D q)
    (fun q => by dsimp only; rw [sub_sub_sub_comm, hh, sub_self]) p (r,false)
  refine ⟨D, 1-t, ?_⟩
  ext p
  simp only [part, mem_filter, mem_univ, true_and]
  rw [show code U D (R p) = x (R p) - t by rw [← ha (R p)]; ring, sub_left_inj]
  simp [x]

#print axioms encode

end RailBridge.Chords
