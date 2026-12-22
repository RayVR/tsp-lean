import JoinFrame

/-!
# Colors at the joined ports

The sign selects the order of the two colors in a piece.
Select the free bits for the required port pattern.
-/

namespace RailBridge.Branch
open Finset Paired PairRank
noncomputable section

variable {B E I L : Type} [Fintype E] [DecidableEq E]
  {d : B × Fin 3 ≃ E × Bool} {arm : Fin 3 → Bool → L}
  {s : Option E} {k : ℕ}

def bias (F : Frame d s k) (z : E → Bool) : Bias B k :=
  fun i c b j =>
    let p := d (b,j)
    (p.2 && (if some p.1 = s then c else z p.1)) ^^ F.sign i b

def paint (F : Frame d s k) (z : E → Bool) (y : B → Menu → L → Bool)
    (x : Draw E k) (a : B × L) : Bool :=
  y a.1 (pick F (bias F z) a.1 x) a.2 ^^ F.sign x.1 a.1

theorem paint_arm (F : Frame d s k) (z : E → Bool) {y : B → Menu → L → Bool}
    (hy : ∀ b m j v, y b m (arm j v) = socketBit m j v)
    (x : Draw E k) (e : E) (u : Socket) :
    paint F z y x (lead d arm e u) = sideBit F z x e u := by
  rcases u with ⟨p,v⟩
  rcases hd : d.symm (e,p) with ⟨b,j⟩
  have he : d (b,j) = (e,p) := (d.symm_apply_eq.mp hd).symm
  have hm : e ∈ F.M x.1 ↔ j = F.index x.1 b := by simpa [he] using F.unique x.1 b j
  simp only [paint,lead,hd,hy,socketBit,pick,sideBit,hm]
  by_cases h : j = F.index x.1 b
  · simp [h]
  have hh := (show ∀ j k : Fin 3, j ≠ k → j = k+1 ∨ j = k+2 by decide) _ _ h
  simp only [if_neg h]
  split
  next h₁ =>
    rw [← h₁]
    simp [bias,he,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  next h₁ =>
    rw [← hh.resolve_left h₁]
    simp [bias,he,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

variable [Fintype B] [DecidableEq B] [DecidableEq I] [Fintype L] [DecidableEq L]
  {g : L → (Fin 3 ⊕ I) × (Fin 3 ⊕ I)}

/-- Reversal preserves parity at the four internal edges. -/
theorem paint_parity (h : Piece g arm) (F : Frame d s k) (z : E → Bool)
    {y : B → Menu → L → Bool}
    (hy : ∀ b m j v, y b m (arm j v) = socketBit m j v)
    (hi : ∀ b m i, Even (∑ e ∈ star g (.inr i), (y b m e).toNat))
    (he : ∀ i, Even (star g (.inr i)).card)
    (hp : ∀ e x, Even (∑ u, (sideBit F z x e u).toNat)) (x : Draw E k) :
    Parity (network d g) (paint F z y x) := by
  rintro (e|⟨b,i⟩)
  · rw [h.star_outside,sum_image (h.lead_inj d e).injOn]
    simp_rw [paint_arm F z hy]
    exact hp e x
  rw [star_inside, sum_image (Prod.mk_right_injective b).injOn]
  let m := pick F (bias F z) b x
  change Even (∑ l ∈ star g (.inr i), (y b m l ^^ F.sign x.1 b).toNat)
  cases F.sign x.1 b
  · simpa using hi b m i
  refine (Nat.even_add.mp ?_).mpr (hi b m i)
  rw [← sum_add_distrib]
  simpa only [show ∀ w : Bool, (w ^^ true).toNat + w.toNat = 1 by decide,
    sum_const,smul_eq_mul,mul_one] using he i

#print axioms paint_parity
end
end RailBridge.Branch
