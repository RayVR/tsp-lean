import FramePaths

/-!
# Marks in each piece

Global marked edges give local marked edges in each piece. Flexibility then
supplies one local row system for each piece.
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

variable {B E I L : Type} [Fintype B] [DecidableEq B] [DecidableEq E]
    [DecidableEq I] [Fintype L] [DecidableEq L]
    {d : B × Fin 3 ≃ E × Bool}
    {g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)} {arm : Fin 3 → Bool → L}

private theorem inside_mark {X : E ⊕ (B × I) → B × L}
    {b : B} {i : I} (hX : X (.inr (b,i)) ∈ star (network d g) (.inr (b,i))) :
    X (.inr (b,i)) = (b,(X (.inr (b,i))).2) ∧
      (X (.inr (b,i))).2 ∈ star g (.inr i) := by
  rw [star_inside] at hX
  obtain ⟨l,hl,heq⟩ := mem_image.mp hX
  rw [← heq]
  exact ⟨rfl,hl⟩

theorem inside_rows (hflex : Flexible g arm)
    {S T : E ⊕ (B × I)} (hne : S ≠ T)
    (hadj : (star (network d g) S ∩ star (network d g) T).Nonempty)
    (A D : E ⊕ (B × I) → B × L)
    (hm : ∀ v, A v ∈ star (network d g) v ∧
      D v ∈ star (network d g) v ∧ A v ≠ D v) :
    ∃ (a : B → I) (y : B → Menu → L → Bool),
      (∀ b, Rows g arm
        (fun i => (A (.inr (b,i))).2)
        (fun i => (D (.inr (b,i))).2)
        (localAt b S) (localAt b T) (a b) (y b)) ∧
      (∀ b i, A (.inr (b,i)) = (b,(A (.inr (b,i))).2)) ∧
      ∀ b i, D (.inr (b,i)) = (b,(D (.inr (b,i))).2) := by
  have hlocal (b : B) (i : I) :
      (A (.inr (b,i))).2 ∈ star g (.inr i) ∧
      (D (.inr (b,i))).2 ∈ star g (.inr i) ∧
      (A (.inr (b,i))).2 ≠ (D (.inr (b,i))).2 := by
    have hA := inside_mark (d := d) (g := g) (hm (.inr (b,i))).1
    have hD := inside_mark (d := d) (g := g) (hm (.inr (b,i))).2.1
    refine ⟨hA.2,hD.2,?_⟩
    intro heq
    apply (hm (.inr (b,i))).2.2
    rw [hA.1,hD.1,heq]
  have hrow (b : B) := hflex
    (fun i => (A (.inr (b,i))).2)
    (fun i => (D (.inr (b,i))).2)
    (hlocal b) (localAt b S) (localAt b T) (near_piece hne hadj b)
  choose a y hy using hrow
  refine ⟨a,y,hy,?_,?_⟩
  · intro b i
    exact (inside_mark (d := d) (g := g) (hm (.inr (b,i))).1).1
  · intro b i
    exact (inside_mark (d := d) (g := g) (hm (.inr (b,i))).2.1).1

theorem outside_sockets (h : Piece g arm)
    (A D : E ⊕ (B × I) → B × L)
    (hm : ∀ v, A v ∈ star (network d g) v ∧
      D v ∈ star (network d g) v ∧ A v ≠ D v) :
    ∃ u v : E → Socket,
      (∀ e, lead d arm e (u e) = A (.inl e)) ∧
      (∀ e, lead d arm e (v e) = D (.inl e)) ∧
      ∀ e, u e ≠ v e := by
  have hA (e : E) : ∃ u, lead d arm e u = A (.inl e) := by
    have hx := (hm (.inl e)).1
    rw [h.star_outside] at hx
    exact mem_image.mp hx |>.imp fun u hu => hu.2
  have hD (e : E) : ∃ v, lead d arm e v = D (.inl e) := by
    have hx := (hm (.inl e)).2.1
    rw [h.star_outside] at hx
    exact mem_image.mp hx |>.imp fun v hv => hv.2
  choose u hu using hA
  choose v hv using hD
  refine ⟨u,v,hu,hv,?_⟩
  intro e heq
  apply (hm (.inl e)).2.2
  rw [← hu e,← hv e,heq]

#print axioms inside_rows
#print axioms outside_sockets
end
end RailBridge.Branch
