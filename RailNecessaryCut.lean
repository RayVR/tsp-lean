import CycleExpansion

/-!
# Necessary cut bound for port permutations

Feasibility or a four-thirds bound for all metrics gives four or more
port arcs across each nonconstant cut of the rails.
-/

namespace CyclePorts

open Finset RailBridge RailMixture FractionalCuts CutObjectives TSPRealTours

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E]

private theorem rail_cut_value
    (C : Equiv.Perm (E × Bool)) (r : W) (L : E → List W)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e)
    (hL : ∀ e, 1 ≤ (L e).length)
    (g : E → Bool) (hg : PathSubtour.Nonconstant g) :
    ∃ P : Finset W, P.Nonempty ∧ P ≠ univ ∧
      (∑ e, line (delta P) (L e)) + portSum r L C (delta P) / 2 =
        ((univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card : ℝ) / 2 := by
  letI : Nonempty E := ⟨(hcover r).choose⟩
  let P : Finset W := univ.filter fun v => g (component L v) = true
  have hP_port (j : E × Bool) : decide (portCity r L j ∈ P) = g j.1 := by
    simp [P, component_eq hdisj (portCity_mem r L hL j)]
  obtain ⟨e₁, e₂, hne⟩ := hg
  let u₁ := portCity r L (e₁, false)
  let u₂ := portCity r L (e₂, false)
  have hu₁ : decide (u₁ ∈ P) = g e₁ := hP_port (e₁, false)
  have hu₂ : decide (u₂ ∈ P) = g e₂ := hP_port (e₂, false)
  have hP_nonempty : P.Nonempty := by
    cases h1 : g e₁ <;> cases h2 : g e₂
    · exact (hne (h1.trans h2.symm)).elim
    · exact ⟨u₂, by simpa [h2] using hu₂⟩
    · exact ⟨u₁, by simpa [h1] using hu₁⟩
    · exact (hne (h1.trans h2.symm)).elim
  have hP_ne_univ : P ≠ univ := by
    intro huniv
    have h1 : g e₁ = true := by simpa [huniv] using hu₁.symm
    have h2 : g e₂ = true := by simpa [huniv] using hu₂.symm
    exact hne (h1.trans h2.symm)
  let δ : Bool → Bool → ℝ := fun a b => if a ≠ b then 1 else 0
  have hdelta : delta P = fun u v => δ (g (component L u)) (g (component L v)) := by
    funext u v
    simp [delta, δ, P]
  have hlines : ∑ e, line (delta P) (L e) = 0 := by
    rw [hdelta]
    refine sum_eq_zero fun e _ => ?_
    exact line_of_constant δ (fun _ => by simp [δ]) (g ∘ component L) (g e) (L e)
      (fun _ hu => congrArg g (component_eq hdisj hu))
  have hports :
      portSum r L C (delta P) =
        ((univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card : ℝ) := by
    unfold portSum
    rw [← sum_boole]
    refine sum_congr rfl fun j _ => ?_
    simp [delta, hP_port]
  exact ⟨P, hP_nonempty, hP_ne_univ, by rw [hlines, zero_add, hports]⟩

/-- A union of entire paths has cut weight equal to half the number of cut arcs. -/
theorem four_of_feasible
    (C : Equiv.Perm (E × Bool)) (r : W) (L : E → List W)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e)
    (hL : ∀ e, 1 ≤ (L e).length) {x : W → W → ℝ} (hx : SubtourFeasible x)
    (hv : ∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
      objective c x = (∑ e, line c (L e)) + portSum r L C c / 2)
    (g : E → Bool) (hg : PathSubtour.Nonconstant g) :
    4 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
  obtain ⟨P, hp, hn, hc⟩ := rail_cut_value C r L hdisj hcover hL g hg
  rw [← hv _ (delta_symm P), objective_delta hx.symm] at hc
  have hl := hx.subtour P hp hn
  rw [hc, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)] at hl
  norm_num at hl
  exact_mod_cast hl

/-- Each nontrivial feasible rail system has no arc internal to one rail.
A loop would leave fewer than four arcs on the singleton cut. -/
theorem loopless_of_four [Nontrivial E] [DecidableEq E] (C : Equiv.Perm (E × Bool))
    (h4 : ∀ g : E → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card)
    (p : E × Bool) : p.1 ≠ (C p).1 := by
  intro he
  obtain ⟨e, he'⟩ := exists_ne p.1
  let g (a : E) := decide (a = p.1)
  let S := ({(p.1,false),(p.1,true)} : Finset (E × Bool))
  let T := S.image C.symm
  have hs (j : E × Bool) : j ∈ S ↔ g j.1 = true := by
    rcases j with ⟨j,_|_⟩ <;> simp [g,S]
  have ht (j : E × Bool) : j ∈ T ↔ g (C j).1 = true := by
    rw [← hs]
    simp [T, Equiv.symm_apply_eq]
  have hl := h4 g ⟨e,p.1,by simp [g,he']⟩
  have hu : 4 ≤ (S ∪ T).card := by
    refine hl.trans (card_le_card ?_)
    intro j hj
    rw [mem_union, hs, ht]
    have h := (mem_filter.mp hj).2
    cases h₁ : g j.1 <;> cases h₂ : g (C j).1 <;> simp [h₁,h₂] at h ⊢
  have hi : 0 < (S ∩ T).card :=
    card_pos.mpr ⟨p,mem_inter.mpr ⟨(hs _).mpr (by simp [g]),(ht _).mpr (by simp [g,he])⟩⟩
  have hc : S.card = 2 := by simp [S]
  have hd : T.card ≤ 2 := card_image_le.trans hc.le
  have heq := card_union_add_card_inter S T
  omega

/-- A four-thirds tour bound for all metrics gives four or more cut arcs. -/
theorem four_of_bound [DecidableEq E]
    (C : Equiv.Perm (E × Bool)) (r : W) (L : E → List W)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e)
    (hL : ∀ e, 1 ≤ (L e).length)
    (hm : ∀ c : W → W → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v z, c u z ≤ c u v + c v z) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤
        4/3 * ((∑ e, line c (L e)) + portSum r L C c / 2)) :
    ∀ g : E → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
  intro g hg
  obtain ⟨P, hp, hn, hc⟩ := rail_cut_value C r L hdisj hcover hL g hg
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := not_forall.mp (mt eq_univ_of_forall hn)
  letI : Nontrivial W := ⟨⟨u, v, fun h => hv (h ▸ hu)⟩⟩
  obtain ⟨l, ht, hle⟩ :=
    hm (delta P) (delta_symm P) (fun u => by simp [delta]) (delta_triangle P)
  obtain ⟨x, hx, _, ho⟩ := tour_point ht
  have hlow : (2 : ℝ) ≤ pathCost (delta P) r l r := by
    rw [← ho (delta P) (delta_symm P), objective_delta hx.symm P]
    exact hx.subtour P ⟨u,hu⟩ hn
  rw [hc] at hle
  have h3 : 3 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
    exact_mod_cast (show (3 : ℝ) ≤ ((univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card : ℝ) by
      linarith)
  have heven : Even (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
    let w : E × Bool → ZMod 2 := fun j => if g j.1 then 1 else 0
    have hterm (j : E × Bool) :
        (if g j.1 ≠ g (C j).1 then (1 : ZMod 2) else 0) = w j + w (C j) := by
      simp only [w]
      cases g j.1 <;> cases g (C j).1 <;> decide
    have hz :
        (((univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card : ℕ) : ZMod 2) = 0 := by
      rw [← sum_boole, sum_congr rfl fun j _ => hterm j]
      simpa using factor_parity C univ univ (fun j => by simp [portDegree]; decide) w
    exact ZMod.eq_zero_iff_even.mp hz
  rcases heven with ⟨m, hm'⟩
  omega

#print axioms loopless_of_four
#print axioms four_of_feasible
#print axioms four_of_bound

end CyclePorts
