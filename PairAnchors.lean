import EdgePrices

/-!
# Two vertices and the rank of each partition

Select two vertices. They can coincide. At each vertex, the color of each
marked edge must connect the vertex to one of the two selected vertices.
Count the colors in which the two vertices have no connection.
The mean of this count is at most one third.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → V × V} {p : I → ℝ} {x : I → E → Bool}

/-- The first pair joins the two selected vertices. The other pairs give a star. -/
theorem rank_of_two_vertices (a b : V) (A B : V → E)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hs : ∀ v, 2/3 ≤ sep p x (A v) (B v))
    (hc : ∀ i v c, (c = x i (A v) ∨ c = x i (B v)) →
      ∀ f : V → Bool, (∀ e ∈ color (x i) c, f (g e).1 = f (g e).2) →
        f v = f a ∨ f v = f b)
    (hab : (∑ j : I × Bool, if ∃ f : V → Bool,
        (∀ e ∈ color (x j.1) j.2, f (g e).1 = f (g e).2) ∧ f a ≠ f b
      then p j.1 else 0) ≤ 1/3) :
    ColorRank g p x := by
  letI : Nonempty V := ⟨a⟩
  let F := univ.image fun v : V => (a,v)
  let r := fun e : V × V => if e.2 = b then 0 else 1
  have he (v) : (a,v) ∈ F := mem_image_of_mem _ (mem_univ v)
  have hF : Connected id F := by
    intro f hf u v
    exact (hf _ (he u)).symm.trans (hf _ (he v))
  apply first_bound (g := g) (fun j : I × Bool => color (x j.1) j.2)
    (fun j => p j.1) (fun j => hp j.1) F r hF (by norm_num : (0:ℝ) ≤ 1/3)
  intro d hd
  obtain ⟨v,_,rfl⟩ := mem_image.mp hd
  by_cases hv : v = b
  · subst v
    refine le_trans ?_ hab
    refine sum_le_sum fun j _ => ?_
    split_ifs with h h' h'
    · exact le_rfl
    · obtain ⟨f,hf,hn,_⟩ := h
      exact False.elim (h' ⟨f,hf,hn⟩)
    · exact hp _
    · exact le_rfl
  have hm (i : I) (c : Bool)
      (h : FirstMiss g (color (x i) c) F r (a,v)) :
      c ≠ x i (A v) ∧ c ≠ x i (B v) := by
    obtain ⟨f,hf,hn,hl⟩ := h
    have hEq : f a = f b := by
      by_contra hne
      have := hl _ (he b) hne
      simp [r,hv] at this
    rw [← not_or]
    intro h'
    exact hn ((hc i v c h' f hf).elim Eq.symm (fun h => hEq.trans h.symm))
  have hu (i : I) (c : Bool) :
      (if FirstMiss g (color (x i) c) F r (a,v) then p i else 0) ≤
      if c ≠ x i (A v) ∧ c ≠ x i (B v) then p i else 0 := by
    split_ifs with h h' h'
    · exact le_rfl
    · exact False.elim (h' (hm i c h))
    · exact hp _
    · exact le_rfl
  have hb := hs v
  unfold sep rate at hb
  rw [Fintype.sum_prod_type]
  refine le_trans (b := ∑ i, (p i - p i * diff (x i (A v)) (x i (B v)))) ?_
    (by rw [sum_sub_distrib,ht]; linarith only [hb])
  apply sum_le_sum
  intro i _
  refine (sum_le_sum (s := univ) fun c _ => hu i c).trans_eq ?_
  cases x i (A v) <;> cases x i (B v) <;> simp [diff]

#print axioms rank_of_two_vertices
end
end RailBridge.Paired

/-!
# The two price inequalities from paths to two vertices

Each sample can have different paths. The two selected vertices must stay
fixed in each distribution. Each root test can use a different pair.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

/-- The paths and the pair bounds suffice for the two price inequalities. -/
theorem prices_of_two_vertices (hg : Quartic g)
    (h : ∀ A B C : V → E, (∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧
        C v ∈ star g (some v) ∧ A v ≠ B v ∧ A v ≠ C v ∧ B v ≠ C v) →
      ∀ e, Ports g e → RootTests fun q =>
      ∃ (a b : V) (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Parity g (x i)) ∧
        (∀ v, 2/3 ≤ sep p x (A v) (B v)) ∧ (∀ v, sep p x (A v) (C v) ≤ 2/3) ∧
        (∀ k, (∑ i, if cutState (x i ∘ e) = k then p i else 0) = q k) ∧
        (∀ i v c, (c = x i (A v) ∨ c = x i (B v)) →
          ∀ f : V → Bool, (∀ d ∈ color (x i) c,
            f (interior g a d).1 = f (interior g a d).2) → f v = f a ∨ f v = f b) ∧
        (∑ j : I × Bool, if ∃ f : V → Bool, (∀ d ∈ color (x j.1) j.2,
            f (interior g a d).1 = f (interior g a d).2) ∧ f a ≠ f b
          then p j.1 else 0) ≤ 1/3) :
    OpenPrices g := by
  apply EdgeResponses.prices hg
  intro A B C hm e he
  obtain ⟨hu,hd⟩ := h A B C hm e he
  constructor
  · obtain ⟨a,b,I,t,p,x,hp,ht,hx,hl,hr,hk,hc,hab⟩ := hu
    exact ⟨a,I,t,p,x,hp,ht,hx,ColorRank.edge hg a
      (rank_of_two_vertices (g := interior g a) (p := p) (x := x) a b A B hp ht hl hc hab),hl,hr,hk⟩
  · intro i j hi hj hn
    obtain ⟨u,v,hu,hv,hs,a,b,I,t,p,x,hp,ht,hx,hl,hr,hk,hc,hab⟩ := hd i j hi hj hn
    exact ⟨u,v,hu,hv,hs,a,I,t,p,x,hp,ht,hx,ColorRank.edge hg a
      (rank_of_two_vertices (g := interior g a) (p := p) (x := x) a b A B hp ht hl hc hab),hl,hr,hk⟩

#print axioms prices_of_two_vertices
end
end RailBridge.Paired
