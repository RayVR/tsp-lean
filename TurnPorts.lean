import UniformLift
import SupportCopies

/-!
# A matching between complete bipartite graphs

Replace each vertex of a bipartite input by a graph with k ports
and k−1 centers. Between different graphs each port has at most
one neighbor. All the external edges retain their weights.
-/

namespace RailBridge.Layers
open Finset FractionalCuts
noncomputable section

open RailBridge.Join

/-- Centers have a left name. Ports have a right name. -/
abbrev PortName (k : ℕ) := Fin (k-1) ⊕ Fin k

abbrev PortSite (V : Type) (k : ℕ) := Σ _ : V, PortName k

variable {V E : Type} {k : ℕ}

private theorem partners [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} (hg : ∀ e, (g e).1 ≠ (g e).2)
    {t : E → Fin k × Fin k}
    (hp : ∀ v (q : Fin k → ℕ),
      (∑ e, ((if (g e).1 = v then q (t e).1 else 0) +
        (if (g e).2 = v then q (t e).2 else 0))) = ∑ p, q p) :
    ∃ m : PortSite V k → PortSite V k,
      ∀ e : E, let a : PortSite V k := ⟨(g e).1, .inr (t e).1⟩
               let b : PortSite V k := ⟨(g e).2, .inr (t e).2⟩
               m a = b ∧ m b = a := by
  let a (e) : PortSite V k := ⟨(g e).1,.inr (t e).1⟩
  let b (e) : PortSite V k := ⟨(g e).2,.inr (t e).2⟩
  let R (u : PortSite V k) (e : E) := a e = u ∨ b e = u
  have unique (u : PortSite V k) (e f : E) (he : R u e) (hf : R u f) : e = f := by
    obtain ⟨v,j⟩ := u
    cases j with
    | inl i => simp [R,a,b] at he
    | inr i =>
      apply port_edge_unique g t hp (v := v) (p := i)
      · simpa [R,a,b] using he
      · simpa [R,a,b] using hf
  classical
  let m (u : PortSite V k) := if h : ∃ e, R u e then
    if a h.choose = u then b h.choose else a h.choose else u
  have hm (u : PortSite V k) (e : E) (he : R u e) :
      m u = if a e = u then b e else a e := by
    have h : ∃ f, R u f := ⟨e,he⟩
    simp only [m,dif_pos h,unique u _ _ h.choose_spec he]
  refine ⟨m,fun e => ?_⟩
  have hn : a e ≠ b e := fun h => hg e (congrArg Sigma.fst h)
  exact ⟨(hm (a e) e (.inl rfl)).trans (if_pos rfl),
    (hm (b e) e (.inr rfl)).trans (if_neg hn)⟩

variable [Fintype V] [DecidableEq V] {x : V → V → ℝ} {d : ℕ}

/-- A uniform point with a bipartite support lifts to a uniform point.
Each external step projects to an edge of the initial support. -/
theorem turn_ports (hx : SubtourFeasible x) (hd : 0 < d)
    (hu : ∀ i j, x i j = 0 ∨ x i j = 1 / (d : ℝ)) {z : V → Bool}
    (hz : ∀ i j, z i = z j → x i j = 0) :
    ∃ (y : PortSite V (2*d) → PortSite V (2*d) → ℝ) (a : PortSite V (2*d) → Bool)
      (m : PortSite V (2*d) → PortSite V (2*d)),
      SubtourFeasible y ∧ (∀ i j, y i j = 0 ∨ y i j = 1 / (d : ℝ)) ∧
      (∀ i j, a i = a j → y i j = 0) ∧
      (∀ i j, 0 < y i j → (i.1 = j.1 ∧ i.2.isRight ≠ j.2.isRight) ∨
        (0 < x i.1 j.1 ∧ i.2.isRight = true ∧ j.2.isRight = true ∧ m i = j ∧ m j = i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        objective (fun i j => c i.1 j.1) y = objective c x := by
  let k := 2*d
  have hk : 2 ≤ k := by unfold k; omega
  haveI : NeZero k := ⟨by omega⟩
  have hscale (i j) : ∃ b : ℕ, (k : ℝ) * x i j = 2 * (b : ℝ) := by
    rcases hu i j with h|h
    · exact ⟨0,by simp [h]⟩
    refine ⟨1,?_⟩
    simp only [k,Nat.cast_mul,Nat.cast_ofNat,h,Nat.cast_one]
    field_simp
  obtain ⟨E,hE,g,hg,hdeg,hcut,heq⟩ := graph_representation hx k (by omega) hscale
  classical
  obtain ⟨t,hp⟩ := ports_exist g hg hdeg
  obtain ⟨m,hm⟩ := partners hg hp
  have he (e) : 0 < x (g e).1 (g e).2 := heq.symm ▸ positive_copy (k := k) hg e
  have ho (e) : z (g e).1 ≠ z (g e).2 := fun h => (he e).ne' (hz _ _ h)
  obtain ⟨a,ha⟩ := expansion_colors t z ho
  let G := bipartiteExpansion g t (k-1)
  refine ⟨graphPoint k G,a,m,expansion_feasible hk hg hcut t hp,?_,ha,?_,?_⟩
  · intro i j
    have h : 2 / (k : ℝ) = 1 / (d : ℝ) := by
      simp only [k,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    exact (regular_bipartite_expansion_simple g hg t hp i j).imp_right (fun h' => h'.trans h)
  · intro i j hij
    obtain ⟨e,he'⟩ := support_copy hij
    rcases e with e|⟨v,u,w⟩
    · rcases he' with h|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h.symm
        exact .inr ⟨he e,rfl,rfl,(hm e).1,(hm e).2⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h.symm
        exact .inr ⟨(hx.symm _ _).symm ▸ he e,rfl,rfl,(hm e).2,(hm e).1⟩
    rcases he' with h|h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h.symm <;>
      exact .inl ⟨rfl,by simp [bipartiteEdges]⟩
  · intro c hs hd'
    rw [heq,graphPoint_cost k g c hs]
    exact expansion_cost t c hs hd'

#print axioms turn_ports

end
end RailBridge.Layers
