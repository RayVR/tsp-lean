import SwitchNetwork
import SwitchPrice
import CycleExpansion

/-!
# A matched port on each pentagon

Start the indices at the matched port of each pentagon. The remaining four ports carry
one copy of each rail. Each of these rails has two ends.
-/

namespace CircuitSwitch

open Finset SquareAxes

variable {I E : Type} {q : (I × Fin 5) ≃ (E × Bool)} {M : Finset E}

/-- Port zero is at the end of a matched rail. -/
def Marked (q : (I × Fin 5) ≃ (E × Bool)) (M : Finset E) : Prop :=
  ∀ i k, (q (i,k)).1 ∈ M ↔ k = 0

def step (k : Fin 4) : Fin 5 := ⟨k.val + 1,by omega⟩

/-- The four active rails in cyclic order. -/
def active (q : (I × Fin 5) ≃ (E × Bool)) (i : I) (k : Fin 4) : E :=
  (q (i,step k)).1

theorem Marked.site (hm : Marked q M) (e : E) (b : Bool) (he : e ∈ M) :
    ∃ i, q (i,0) = (e,b) := by
  obtain ⟨⟨i,j⟩,h⟩ := q.surjective (e,b)
  have hj := (hm i j).mp (by simpa [h] using he)
  exact ⟨i,hj ▸ h⟩

theorem Marked.single (hm : Marked q M) (e : E) (b : Bool) (he : e ∉ M) :
    ∃ i k, q (i,step k) = (e,b) := by
  obtain ⟨⟨i,j⟩,h⟩ := q.surjective (e,b)
  have hj : j ≠ 0 := fun hj => he (by simpa [h] using (hm i j).mpr hj)
  have hstep : ∀ u : Fin 5, u ≠ 0 → ∃ k, step k = u := by decide
  obtain ⟨k,hk⟩ := hstep j hj
  exact ⟨i,k,by rw [hk,h]⟩

variable [Fintype I] [Fintype E] [DecidableEq E]

/-- Count one contribution at each end of each single rail. -/
theorem Marked.sum_active {A : Type} [AddCommMonoid A] (hm : Marked q M)
    (f : E × Bool → A) :
    (∑ i, ∑ k, f (q (i,step k))) = ∑ e ∈ Mᶜ, (f (e,false) + f (e,true)) := by
  let g (z : E × Bool) := if z.1 ∈ M then 0 else f z
  have he := Equiv.sum_comp q g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  calc
    _ = ∑ i, ∑ k, g (q (i,k)) := by
      apply sum_congr rfl
      intro i _
      simp only [g,hm i,Fin.sum_univ_four,Fin.sum_univ_succ]
      simp [step]
      rfl
    _ = ∑ e, ∑ b, g (e,b) := he
    _ = _ := by
      rw [compl_eq_univ_sdiff,sdiff_eq_filter,sum_filter]
      apply sum_congr rfl
      intro e _
      by_cases h : e ∈ M <;> simp [Fintype.sum_bool,g,h,add_comm]

omit [DecidableEq E] in
theorem Marked.parity (hm : Marked q M) (g : E → Bool) :
    Even (∑ i, ones (g ∘ active q i)) := by
  classical
  have he := hm.sum_active (fun z => bit (g z.1))
  unfold ones
  change Even (∑ i, ∑ k, bit (g (q (i,step k)).1))
  rw [he]
  exact even_sum _ (fun e _ => ⟨bit (g e),rfl⟩)

/-- Start the cyclic order at the selected port of each pentagon. -/
def rotate (p : (E × Bool) ≃ (I × Fin 5)) (a : I → Fin 5) : (I × Fin 5) ≃ (E × Bool) where
  toFun z := p.symm (z.1,a z.1 + z.2)
  invFun z := ((p z).1, (p z).2 - a (p z).1)
  left_inv := by rintro ⟨i,k⟩; simp
  right_inv := by intro z; simp

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem rotate_marked (p : (E × Bool) ≃ (I × Fin 5)) (a : I → Fin 5)
    (h : ∀ i k, (p.symm (i,k)).1 ∈ M ↔ k = a i) : Marked (rotate p a) M := by
  intro i k
  change (p.symm (i,a i + k)).1 ∈ M ↔ _
  rw [h,add_eq_left]

#print axioms Marked.site
#print axioms Marked.single
#print axioms Marked.sum_active
#print axioms Marked.parity
#print axioms rotate_marked

end CircuitSwitch

/-!
## Subtour cut bound on pentagons

A two-color cut on the rails has four or more edges on the pentagons.
Two or more sites have two colors. Each gives two or more cut edges.
-/

namespace CircuitSwitch

open Finset

variable {I E : Type} [Fintype I] [Fintype E] {q : (I × Fin 5) ≃ (E × Bool)} {M : Finset E}

/-- A two-color cut on the rails has four or more cut edges. -/
theorem Marked.four (hm : Marked q M) (hs : Protected (active q))
    (hl : ∀ e, (q.symm (e,false)).1 ≠ (q.symm (e,true)).1)
    (C : Equiv.Perm (E × Bool)) (hc : ∀ i j, C (q (i,j)) = q (i,j+1))
    (g : E → Bool) (hg : PathSubtour.Nonconstant g) :
    4 ≤ (univ.filter fun z : E × Bool => g z.1 ≠ g (C z).1).card := by
  have hC : ∀ z, q.symm (C z) = ((q.symm z).1,(q.symm z).2 + 1) := by
    intro z
    have hz := hc (q.symm z).1 (q.symm z).2
    simp only [Prod.mk.eta,Equiv.apply_symm_apply] at hz
    rw [hz,Equiv.symm_apply_apply]
  apply CyclePorts.circle_count q.symm C hC (d := 2) g (fun x => g (q x).1)
    (fun z => by simp)
  by_contra! hlt
  let S := univ.filter fun i : I => ∃ j k : Fin 5, g (q (i,j)).1 ≠ g (q (i,k)).1
  have hS : S.card < 2 := hlt
  classical
  have hmono : ∀ i ∉ S, ∀ j k : Fin 5, g (q (i,j)).1 = g (q (i,k)).1 := by
    intro i hi j k
    by_contra hne
    exact hi (mem_filter.mpr ⟨mem_univ i,j,k,hne⟩)
  have hflat : ∀ i ∉ S, Flat (g ∘ active q i) := by
    intro i hi
    refine ⟨?_,?_,?_⟩ <;> exact hmono i hi _ _
  have heven : ∀ i, Even (ones (g ∘ active q i)) := by
    intro i
    by_cases hi : i ∈ S
    · have hrest : Even (∑ j ∈ univ.erase i, ones (g ∘ active q j)) := by
        apply even_sum
        intro j hj
        have hjS : j ∉ S := by
          intro hjm
          have h2 : 1 < S.card := one_lt_card.mpr ⟨j,hjm,i,hi,(mem_erase.mp hj).1⟩
          omega
        exact ((hflat j hjS).pairs false).even
      have htot := hm.parity g
      rw [← add_sum_erase _ _ (mem_univ i),Nat.even_add] at htot
      exact htot.mpr hrest
    · exact ((hflat i hi).pairs false).even
  have hnoact : ¬ActiveCut (active q) g := by
    intro hact
    have h3 := hs g hact heven
    have hsub : (univ.filter fun i => ¬Flat (g ∘ active q i)) ⊆ S := by
      intro i hi
      by_contra hiS
      exact (mem_filter.mp hi).2 (hflat i hiS)
    have hle := card_le_card hsub
    omega
  obtain ⟨u,v,huv⟩ := hg
  let i₀ := (q.symm (u,false)).1
  have hact_eq : ∀ i k, g (active q i k) = g (active q i₀ 0) := by
    intro i k
    by_contra hne
    exact hnoact ⟨i,i₀,k,0,hne⟩
  have hconst : ∀ e : E, g e = g (active q i₀ 0) := by
    intro e
    have hex : ∃ b : Bool, (q.symm (e,b)).1 ∉ S := by
      by_cases h0 : (q.symm (e,false)).1 ∈ S
      · refine ⟨true,fun h1 => ?_⟩
        have h2 : 1 < S.card := one_lt_card.mpr ⟨_,h0,_,h1,hl e⟩
        omega
      · exact ⟨false,h0⟩
    obtain ⟨b,hb⟩ := hex
    let i := (q.symm (e,b)).1
    let j := (q.symm (e,b)).2
    have hq : (q (i,j)).1 = e := by
      change (q (q.symm (e,b))).1 = e
      simp
    calc
      g e = g (q (i,j)).1 := by rw [hq]
      _ = g (q (i,step 0)).1 := hmono i hb j (step 0)
      _ = g (active q i 0) := rfl
      _ = g (active q i₀ 0) := hact_eq i 0
  exact huv ((hconst u).trans (hconst v).symm)

#print axioms Marked.four

end CircuitSwitch
