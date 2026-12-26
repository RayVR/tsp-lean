import OpenShore

/-!
# Replacement of all children by connected shores

A compatible pattern fixes the parity at each end of an edge.
The sum of the child cut equations cancels the internal incidences.
-/
namespace CutParityLaw

open Finset

noncomputable section

open RailBridge

variable {I B : Type} [Fintype I] [Fintype B]
    {V E : I → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {r : Ω → Pattern}
    {t : Ω → I → Pattern} {m : Ω → B → ℕ} {k : Fin 3}

/-- Vertex at a specified port of a child. -/
def locate (a : ∀ i, Fin 4 → V i) (p : I × Fin 4) : Σ i, V i :=
  ⟨p.1,a p.1 p.2⟩

/-- Keep the internal edges of the children and connect the specified ports. -/
def join (g : ∀ i, E i → V i × V i) (a : ∀ i, Fin 4 → V i)
    (e : B → (I × Fin 4) × (I × Fin 4)) :
    ((Σ i, E i) ⊕ B) → (Σ i, V i) × (Σ i, V i)
  | .inl ⟨i,d⟩ => (⟨i,(g i d).1⟩,⟨i,(g i d).2⟩)
  | .inr b => (locate a (e b).1,locate a (e b).2)

def copies (y : ∀ i, E i → ℕ) (d : B → ℕ) : (Σ i, E i) ⊕ B → ℕ
  | .inl ⟨i,j⟩ => y i j
  | .inr b => d b

theorem join_connected {y : ∀ i, E i → ℕ} {n : B → ℕ}
    (hy : ∀ i, Connected (g i) (univ.filter fun b => 0 < y i b))
    (hc : Connected (lower e) (univ.filter fun b => 0 < n b)) :
    Connected (join g a e) (univ.filter fun b => 0 < copies y n b) := by
  intro z hz p q
  let f (i : I) := z ⟨i,a i 0⟩
  have hi (i : I) (v : V i) : z ⟨i,v⟩ = f i := by
    apply hy i (fun w => z ⟨i,w⟩) _ v (a i 0)
    intro d hd
    exact hz (.inl ⟨i,d⟩) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hd).2⟩)
  have hb (b) (hp : b ∈ univ.filter fun d => 0 < n d) :
      f (lower e b).1 = f (lower e b).2 := by
    change f (e b).1.1 = f (e b).2.1
    rw [← hi _ (a _ (e b).1.2),← hi _ (a _ (e b).2.2)]
    exact hz (.inr b) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩)
  exact (hi p.1 p.2).trans ((hc f hb p.1 q.1).trans (hi q.1 q.2).symm)

theorem join_walk {y : ∀ i, E i → ℕ} {n : B → ℕ} {p : I → Pattern}
    (hy : ∀ i, Fills (g i) (a i) (p i) (y i))
    (hc : Connected (lower e) (univ.filter fun b => 0 < n b))
    (δ : (I × Fin 4 → Bool) → ℕ)
    (hp : ∀ f, Even ((∑ i, pins (p i) (fun j => f (i,j))) + (crossing e n f + δ f))) :
    Connected (join g a e) (univ.filter fun b => 0 < copies y n b) ∧
    ∀ z, Even (crossing (join g a e) (copies y n) z + δ (z ∘ locate a)) := by
  refine ⟨join_connected (fun i => (hy i).connected) hc, ?_⟩
  intro z
  let f := z ∘ locate a
  have he := hp f
  have hh := even_sum (s := (univ : Finset I)) _ (fun i _ =>
    (hy i).even (fun v => z ⟨i,v⟩))
  rw [sum_add_distrib] at hh
  have hs :
      crossing (join g a e) (copies y n) z =
      (∑ i, crossing (g i) (y i) (fun v => z ⟨i,v⟩)) + crossing e n f := by
    rw [crossing,Fintype.sum_sum_type,Fintype.sum_sigma]
    rfl
  rw [hs,add_assoc,Nat.even_add]
  exact (Nat.even_add.mp hh).trans (Nat.even_add.mp he)

theorem Rule.fills (h : Rule u e k μ r t m) (x : Ω) {y : ∀ i, E i → ℕ}
    (hy : ∀ i, Fills (g i) (a i) (t x i) (y i)) :
    Fills (join g a e) (locate a ∘ u) (r x) (copies y (m x)) := by
  obtain ⟨hc,he⟩ := join_walk hy (h.connected x) (fun f => pins (r x) (f ∘ u)) (h.even x)
  exact ⟨hc,he⟩

#print axioms join_walk
#print axioms Rule.fills

end
end CutParityLaw
