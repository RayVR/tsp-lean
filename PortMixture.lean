import PortCount
import PortAverage

/-!
# A uniform choice of a root edge

For each root edge select two vertices. One is the far end of that edge.
The other vertex can change with the edge.
Each sample has two colors at each selected vertex.
The four distributions together satisfy the rank bound on interior edges.
-/

namespace RailBridge.Paired
open Finset PairRank Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {e : Fin 4 → E} {b a : Fin 4 → V}
    {I : Fin 4 → Type} [∀ j, Fintype (I j)]
    {p : ∀ j, I j → ℝ} {x : ∀ j, I j → E → Bool}

theorem port_mixture (hg : Quartic g) (he : Ports g e) (h6 : SixCuts g)
    (hb : ∀ j, g (e j) = (none,some (b j)) ∨ g (e j) = (some (b j),none))
    (hne : ∀ j, b j ≠ a j)
    (hp : ∀ j i, 0 ≤ p j i) (hx : ∀ j i, Parity g (x j i))
    (hc : ∀ j i c (z : Option V → Bool), Flat g (color (x j i) c) z → ∀ u v : V,
      (∃ d ∈ star g (some u), x j i d = c) → (∃ d ∈ star g (some v), x j i d = c) →
      z (some u) = z (some v))
    (hs : ∀ j i c, ∃ d ∈ star g (some (b j)), x j i d = c)
    (ha : ∀ j i c, ∃ d ∈ star g (some (a j)), x j i d = c)
    (hm : ∀ j v, (∑ t : I j × Bool, if ∀ d ∈ star g (some v), x j t.1 d ≠ t.2
      then p j t.1 else 0) ≤ 1/3)
    (hr : ∀ j, (∑ t : I j × Bool, if ∀ k, x j t.1 (e k) = t.2 then p j t.1 else 0) ≤ 1/3)
    (r : V) :
    EdgeRank (interior g r) (fun t : Σ j, I j => p t.1 t.2 / 4) (fun t => x t.1 t.2) := by
  intro P f hf
  let L := clusters (interior g r) Pᶜ univ
  let l := HalfCuts.label L
  have hl : Function.Surjective l := HalfCuts.label_surjective L
  have hflat : Flat (interior g r) Pᶜ l := by
    intro d hd
    have hmem : (interior g r d).2 ∈ L.part (interior g r d).1 := by
      rw [mem_part]
      exact ⟨mem_univ _,mem_univ _,fun t ht => ht d (mem_inter.mpr ⟨hd,by simp⟩)⟩
    exact Subtype.ext (L.part_eq_of_mem (L.part_mem.mpr (mem_univ _)) hmem).symm
  let q (j : Fin 4) (t : I j × Bool) := f (⟨j,t.1⟩,t.2)
  have hv (j : Fin 4) : ∀ t : I j × Bool,
      Respects (interior g r) l (color (x j t.1) t.2) (q j t) :=
    fun t => respects_free (hf (⟨j,t.1⟩,t.2))
  have h := sum_le_sum (s := univ) fun j _ =>
    port_average hg he hb (hp j) (hx j) hl (hv j) (hc j) (hs j) (ha j) (hm j) (hr j)
  rw [← mul_sum,sum_add_distrib,sum_const,← sum_filter,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at h
  have hk := Nat.cast_le (α := ℝ) |>.mpr (port_count hg h6 hl hne hflat)
  push_cast at hk h
  simp only [Fintype.sum_prod_type,q,deficit] at h
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma,div_mul_eq_mul_div,← sum_div]
  rw [sum_const,nsmul_eq_mul]
  linarith

#print axioms port_mixture

end
end RailBridge.Paired
