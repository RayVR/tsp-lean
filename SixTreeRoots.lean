import SixTreeBlocks
import ShoreRoot

/-!
# Six rooted trees with half marginals

Each edge occurs three times before repair and once in the joins.
Each triple uses every edge twice after repair. Each initial set
remains connected after deletion of the root.
-/

namespace CutParityLaw.Six

open Finset RailBridge PathPair
noncomputable section
local notation "𝔽" => ZMod 2

/-- Select one original set and the two rows that agree with it off the reserve. -/
def triple (s : Bool) (i : Fin 3) : Row :=
  if i = 0 then (0,s) else (if s then 2 else 1,decide (i = 2))

theorem Loads.triple_sum {h j : Row → ℕ} (hl : Loads h j) (s : Bool) :
    (∑ i, (h (triple s i) + j (triple s i))) = 2 := by
  have he := hl.2.2.2 s
  cases s <;>
    simp [triple,side,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool] at he ⊢ <;> omega

/-- Repeat a pair that crosses the original division and avoids the given port. -/
theorem choose_pair (p : Pattern) (hp : p.1 < 3) (d : Fin 4) :
    ∃ q : Pattern, q.1 < 3 ∧ (∑ j, bit (parity q j)) = 0 ∧ turn p (parity q) = 1 ∧
      (∀ x, (∑ j, (mask (parity p j) (parity q j) x).toNat) = 2) ∧
      ∀ j, (∑ i, (mask (parity p j) (parity q j) (triple (parity p d) i)).toNat) =
        if j = d then 0 else 2 := by
  simp only [turn,Fin.sum_univ_four,Fin.sum_univ_three]
  decide +revert

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V}

/-- A top division needs only the inputs where the repeated pair crosses it. -/
def Top (g : E → V × V) (a : Fin 4 → V) : Prop :=
  ∃ p : Pattern, p.1 < 3 ∧ ∀ q : Pattern, q.1 < 3 → (∑ j, bit (parity q j)) = 0 →
    turn p (parity q) = 1 → Accepts g a p (parity q)

theorem Flexible.top (h : Flexible g a) : Top g a := by
  exact ⟨(0,false),by decide,fun q _ hf ht => h _ (by decide) _ hf (fun hn => (hn ht).elim)⟩

/-- Only one decomposition into paths is necessary at the top. -/
theorem top_of_paths {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {U D : I → Type} [∀ i, Fintype (D i)]
    {c : ∀ i, Fin 4 → U i} {G : ∀ i, D i → U i × U i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (hn : 2 ≤ Fintype.card I) (hs : ∀ i, Flexible (G i) (c i)) :
    Top (join G c e) (locate c ∘ u) :=
  ⟨A.root,A.pair,fun _ _ hf _ => attach A hu hn hs _ hf⟩

/-- At half marginals connectivity forces the tree size in each row. -/
theorem tree_size [Fintype V] {I : Type} [Fintype I] {m : ℕ}
    (hsize : Fintype.card E + 2 = 2 * Fintype.card V) (hn : Fintype.card I = 2 * m)
    {H : I → E → ℕ} (hl : ∀ e, (∑ x, H x e) = m)
    (hc : ∀ x, Connected g (univ.filter fun e => 0 < H x e)) (x : I) :
    (∑ e, H x e) + 1 = Fintype.card V := by
  classical
  have hle (y : I) : Fintype.card V ≤ (∑ e, H y e) + 1 := by
    have h := connected_rank (S := ∅) (F := univ.filter fun e => 0 < H y e)
      (ends := g) (by simpa using hc y) id (by simp)
    simp only [image_id,card_univ] at h
    have h' : (univ.filter fun e => 0 < H y e).card ≤ ∑ e, H y e := by
      simpa only [sum_boole,Nat.cast_id] using
        (show (∑ e, if 0 < H y e then 1 else 0) ≤ ∑ e, H y e from
          sum_le_sum fun e _ => by split <;> omega)
    omega
  apply le_antisymm _ (hle x)
  apply le_of_not_gt
  intro hx
  have hlt : (∑ _ : I, Fintype.card V) < ∑ y, ((∑ e, H y e) + 1) :=
    sum_lt_sum (fun y _ => hle y) ⟨x,mem_univ _,hx⟩
  rw [sum_add_distrib,sum_comm] at hlt
  simp only [hl,sum_const,nsmul_eq_mul,card_univ,hn,Nat.cast_id] at hlt
  nlinarith only [hlt,congrArg (· * m) hsize]

private def roots (p q : Pattern) (x : Row) (i : Fin 4) :=
  tree (parity p i) (parity q i ^^ !parity p i) (parity q i) x

private theorem root_pairs (p q : Pattern) (hp : p.1 < 3) (hq : q.1 < 3)
    (ht : turn p (parity q) = 1) :
    (∀ x, (∑ j, (roots p q x j).toNat) = 2) ∧
    ∀ i j, i ≠ j → (∑ x, (roots p q x i).toNat * (roots p q x j).toNat) = 1 := by
  simp only [turn,Fin.sum_univ_four,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool] at ht ⊢
  decide +revert

/-- Adjust the join at the root for any choice of initial edges there. -/
theorem toggle {H J : E → ℕ} {p : Pattern} (h : Fills g a p (H + J)) (b : Fin 4 → Bool)
    (z : Option V → Bool) :
    Even (crossing (close g a) (Sum.elim H (fun i => (b i).toNat) +
      Sum.elim J (fun i => (b i ^^ parity p i).toNat)) z) := by
  apply (Nat.even_add.mp (show Even (crossing (close g a) _ z +
      crossing (close g a) (closedCopies (H + J) p) z) from ?_)).mpr (h.close_even z)
  rw [crossing,crossing,← sum_add_distrib]
  apply Finset.even_sum
  intro e _
  split
  · cases e with
    | inl d => exact ⟨H d + J d,rfl⟩
    | inr j =>
      change Even ((b j).toNat + (b j ^^ parity p j).toNat + (parity p j).toNat)
      exact (show ∀ a b : Bool, Even (a.toNat + (a ^^ b).toNat + b.toNat) by
        simp only [Nat.even_iff]; decide) _ _
  · simp

/-- Six rooted one-trees have half marginals and use every root pair once.
Their six joins partition the edge copies. Each repaired triple uses every edge twice. -/
theorem Top.correlated [Fintype V] (h : Top g a)
    (hsize : Fintype.card E + 2 = 2 * Fintype.card V) :
    ∃ H J : Row → E ⊕ Fin 4 → ℕ,
      (∀ e, Loads (fun x => H x e) (fun x => J x e)) ∧
      (∀ x, Connected g (univ.filter fun e => 0 < H x (.inl e))) ∧
      (∀ x, (∑ e, H x (.inl e)) + 1 = Fintype.card V) ∧
      (∀ x, (∑ j, H x (.inr j)) = 2) ∧
      (∀ i j, i ≠ j → (∑ x, H x (.inr i) * H x (.inr j)) = 1) ∧
      ∀ x z, Even (crossing (close g a) (H x + J x) z) := by
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨q,hq,hf,ht,_⟩ := choose_pair p hp 0
  obtain ⟨r,H,J,hr,hL,hc,hw⟩ := hs q hq hf ht
  let b := roots p q
  let T (x : Row) := Sum.elim (H x) (fun i => (b x i).toNat)
  let D (x : Row) := Sum.elim (J x) (fun i => (b x i ^^ parity (r x) i).toNat)
  obtain ⟨htwo,hpairs⟩ := root_pairs p q hp hq ht
  refine ⟨T,D,?_,hc,tree_size hsize (m := 3) (by simp [Row]) (fun e => (hL e).2.1) hc,
    htwo,hpairs,fun x => toggle (hw x) (b x)⟩
  · rintro (e|j)
    · exact hL e
    change Loads (fun x => (b x j).toNat) (fun x => (b x j ^^ parity (r x) j).toNat)
    simp_rw [hr]
    exact counts _ _ _ _ (fun he => by simp [he]) (fun _ => rfl)

#print axioms Top.correlated

#print axioms top_of_paths

end
end CutParityLaw.Six
