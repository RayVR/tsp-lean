import TurnJoins.Cuts
import TurnJoins.Bipartite

/-!
# A prescribed turn at every vertex after all joins

Choose the reference factor on the full graph. The two edges of every
prescribed turn belong to different factors. One integral choice of
repairs suffices for the entire graph.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

omit [Fintype V] in
theorem FitsTurns.walks [Nonempty V] (h : FitsTurns g X g) (hg : Quartic g) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : Fin (3*(800*m)) → E → ℕ,
      (∀ i v, Even (∑ e ∈ star g v, f i e)) ∧
      (∀ i, Connected g (univ.filter fun e => 0 < f i e)) ∧
      (∀ i e, f i e ≤ 2) ∧ (∀ e, (∑ i, f i e) ≤ 1598*m) ∧
      ∀ v a b, a ∈ star g v → b ∈ star g v → ¬ (a ∈ X ↔ b ∈ X) →
        (univ.filter fun i => Odd (f i a + f i b)).card = 1600*m := by
  obtain ⟨J,_,m,x,ht,hp⟩ := h
  have hc := connected_of_four_cuts hg.cuts
  obtain ⟨F,hc',hb⟩ := repair_pack (g := fun _ : J × Bool => g)
    (S := fun i => color (x i.1) i.2) (b := fun _ => 199*m) (fun _ => hc)
    (fun P => by rw [Fintype.sum_prod_type,sum_const,smul_eq_mul,mul_comm]; exact hp P)
  refine ⟨m,ht.pos,assemble_turns hg ht.size ht.even ?_ hc' hb⟩
  intro v a b ha hb' hx hy
  have h := ht.counts v a ha b hb' (fun e => hy (e ▸ hx))
  simpa [hx,hy,jump] using h

theorem TenPieces.inhabited (h : TenPieces g) : Nonempty V := by
  cases h with
  | one hl => exact Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hl.order)
  | @balanced _ _ _ _ _ r => exact ⟨r.val⟩
  | join S r => exact ⟨r.val⟩

/-- Every turn can be chosen in advance. Each edge has a strict saving
of one use per 1200 walks, independent of the number of joins. -/
theorem TenPieces.walks (h : TenPieces g) (hd : ∀ v, (star g v).card = 4)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (a b : V → E) (hp : ∀ v, a v ∈ star g v ∧ b v ∈ star g v ∧ a v ≠ b v) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : Fin (3*(800*m)) → E → ℕ,
      (∀ i v, Even (∑ e ∈ star g v, f i e)) ∧
      (∀ i, Connected g (univ.filter fun e => 0 < f i e)) ∧
      (∀ i e, f i e ≤ 2) ∧ (∀ e, (∑ i, f i e) ≤ 1598*m) ∧
      ∀ v, (univ.filter fun i => Odd (f i (a v) + f i (b v))).card = 1600*m := by
  letI : Nonempty V := h.inhabited
  have hg : Quartic g := ⟨hd,h.cuts⟩
  obtain ⟨z,hz⟩ := h.bipartite
  obtain ⟨y,_,ht,hc⟩ := bipartite_marks hg z (fun e => hz e (hl e)) a b hp
  let X := univ.filter fun e => y e = 0
  have hx (v) : (X ∩ star g v).card = 2 := by
    simpa only [X,filter_inter,univ_inter] using hc v 0
  obtain ⟨m,hm,f,he,hc',hu,hb,hmk⟩ := (h.fits hg hx).walks hg
  refine ⟨m,hm,f,he,hc',hu,hb,fun v => hmk v _ _ (hp v).1 (hp v).2.1 ?_⟩
  simp only [X,mem_filter,mem_univ,true_and]
  exact (show ∀ k l : ZMod 2, k ≠ l → ¬ (k = 0 ↔ l = 0) by decide) _ _ (ht v)

#print axioms TenPieces.walks


end
end RailBridge.FactorSwap
