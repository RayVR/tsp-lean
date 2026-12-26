import TripleTurns

/-!
# Substitution with one decomposition into paths

Select one bit for each child. Bit one permits any child division.
Bit zero requires the division of the paths at the child.
The sum modulo two is the bit available to the parent.
-/

namespace CutParityLaw.Six

open Finset RailBridge PathPair
noncomputable section
local notation "𝔽" => ZMod 2

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {U D : I → Type} [∀ i, Fintype (D i)]
    {c : ∀ i, Fin 4 → U i} {G : ∀ i, D i → U i × U i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

omit [DecidableEq I] [DecidableEq B] in
/-- Combine three connected rows. Each child sees the parity of the
number of copies at each of its pins. -/
theorem join_rows (hu : Function.Bijective (pinList u e))
    {w : Fin 3 → Fin 4 → Bool} {v : I → Fin 3 → Fin 4 → Bool}
    (r : Fin 3 → Pattern) (n : Fin 3 → B → ℕ)
    (hr : ∀ x j, parity (r x) j = w x j)
    (hs : ∀ i, FillsThree (G i) (c i) (v i))
    (hn : ∀ b, (∑ x, n x b) = 2)
    (hc : ∀ x, Connected (lower e) (univ.filter fun b => 0 < n x b))
    (hp : ∀ x j, v (u j).1 x (u j).2 = parity (r x) j)
    (hd : ∀ x b, (v (e b).1.1 x (e b).1.2).toNat = n x b % 2 ∧
      (v (e b).2.1 x (e b).2.2).toNat = n x b % 2) :
    FillsThree (join G c e) (locate c ∘ u) w := by
  choose t Y hτ hY hfill using hs
  refine ⟨r,fun x => copies (fun i => Y i x) (n x),hr,?_,?_⟩
  · rintro (⟨i,d⟩|b)
    · exact hY i d
    exact hn b
  intro x
  have hp' (j : Fin 4) : parity (t (u j).1 x) (u j).2 = parity (r x) j := by
    rw [hτ,hp]
  have hd' (b : B) : (parity (t (e b).1.1 x) (e b).1.2).toNat = n x b % 2 ∧
      (parity (t (e b).2.1 x) (e b).2.2).toNat = n x b % 2 := by
    rw [hτ,hτ]
    exact hd x b
  obtain ⟨hl,he'⟩ := join_walk (fun i => hfill i x) (hc x) (fun w => pins (r x) (w ∘ u))
    (pin_balance hu _ (fun i => t i x) _ hp' hd')
  exact ⟨hl,he'⟩

/-- The parent turn is the sum of the child turns. Only a zero turn
requires agreement on the division at a cut. -/
theorem join_triples (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (z : I → 𝔽) (hs : ∀ i, TripleRows (G i) (c i) (z i) (A.child i).1) :
    TripleRows (join G c e) (locate c ∘ u) (∑ i, z i) A.root.1 := by
  apply TripleRows.of_pair A.root A.pair
  intro f hf ht s
  obtain ⟨F,v,he,hz,hv,hb⟩ := A.mix hu f hf z ht.symm
  obtain ⟨r,hr⟩ := patterns A.root f hf
  obtain ⟨H,J,hcount,hconn,hm⟩ := path_connection A F v hb
  let n (i) := H (triple s i) + J (triple s i)
  refine join_rows hu (v := fun i => layout (A.child i) (v i) s)
    (r ∘ triple s) n (fun i => hr _) (fun i => hs i (A.child i) (A.pairs i) (v i) (he i)
      (hz i) (fun _ => rfl) s) (fun b => (hcount b).triple_sum s) ?_ ?_ (fun x => hm (triple s x))
  · intro x
    apply connected_mono (hconn (triple s x))
    intro b h
    exact mem_filter.mpr ⟨mem_univ _,Nat.add_pos_left (mem_filter.mp h).2 _⟩
  intro x j
  change mask (parity (A.child (u j).1) (u j).2) (v (u j).1 (u j).2) (triple s x) =
    parity (r (triple s x)) j
  rw [hr,A.pins,hv]

/-- An odd number of children needs only triangles at the children.
No path division has to agree across any cut. -/
theorem odd_children (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (ho : Odd (Fintype.card I))
    (hs : ∀ i, TripleRows (G i) (c i) 1 0) :
    TripleRows (join G c e) (locate c ∘ u) 1 0 := by
  have h := join_triples A hu (fun _ => 1) (fun i => (hs i).change _)
  have he : (∑ _ : I, (1 : 𝔽)) = 1 := by
    obtain ⟨n,hn⟩ := ho
    simp [hn,CharTwo.two_eq_zero]
  rw [he] at h
  exact h.change _

/-- If one child accepts either turn, the parent can prescribe the turn.
The other children need only triangles. -/
theorem free_child (A : PathPair u e) (hu : Function.Bijective (pinList u e))
    (hs : ∀ i, TripleRows (G i) (c i) 1 0) (w : I)
    (hw : TripleRows (G w) (c w) 0 (A.child w).1) (t : 𝔽) :
    TripleRows (join G c e) (locate c ∘ u) t A.root.1 := by
  let z (i : I) := (1 : 𝔽) + if i = w then t + ∑ _ : I, (1 : 𝔽) else 0
  have hz : ∑ i, z i = t := by
    simp only [z,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  rw [← hz]
  apply join_triples A hu
  intro i
  by_cases h : z i = 1
  · rw [h]
    exact (hs i).change _
  have hi : i = w := by by_contra hn; simp [z,hn] at h
  subst i
  rwa [(show ∀ y : 𝔽, y ≠ 1 → y = 0 by decide) _ h]

#print axioms join_triples
#print axioms odd_children
#print axioms free_child

end
end CutParityLaw.Six
