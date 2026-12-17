import PlantedValues
import RoleDecode

/-!
# An exact matrix algorithm and a constant gap at linear order

A fixed machine reads an integer distance matrix in the input city order.
It returns the incidence matrix of a tour of minimum cost.
The zero assignment must minimize the error.
The machine does not test the promise.
-/

namespace XorTour
open XorExpansion TripleMetric TSPRealTours Finset StandardSA
noncomputable section

/-- A row-major matrix in the order of the supplied city names. -/
def matrixOrder {V : Type} [Fintype V] (e : Fin (Fintype.card V) ≃ V) : List (V × V) :=
  let labels := (List.finRange _).map e
  labels ×ˢ labels

theorem matrix_complete {V : Type} [Fintype V] (e : Fin (Fintype.card V) ≃ V) :
    (matrixOrder e).Nodup ∧ (∀ z, z ∈ matrixOrder e) ∧
      (matrixOrder e).length = Fintype.card V ^ 2 := by
  have hn := (List.nodup_finRange _).map e.injective
  refine ⟨hn.product hn,?_,by simp [matrixOrder,sq,List.length_product]⟩
  rintro ⟨u,v⟩
  exact List.mem_product.mpr ⟨List.mem_map.mpr ⟨e.symm u,by simp,e.apply_symm_apply u⟩,
    List.mem_map.mpr ⟨e.symm v,by simp,e.apply_symm_apply v⟩⟩

/-- The machine takes two steps for each matrix entry and two more steps.
The same matrix has a fixed relative gap for the two standard hierarchies. -/
theorem simultaneous {n d : ℕ}
    (hd : 1 ≤ d) (hsize : 2^65*(8*(15*d)) ≤ n) :
    letI : LinearOrder (City (Node n)) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    let N := Fintype.card (City (Node n))
    N = 10443*n ∧
    ∃ (P : Ports n) (b : Eqn n → Bool) (F C : ℝ),
      let c := fun u v => (table P b u v:ℝ)
      (∀ u, table P b u u = 0) ∧ (∀ u v, u ≠ v → 0 < table P b u v) ∧
      (∀ u v, table P b u v = table P b v u) ∧
      (∀ u v w, table P b u w ≤ table P b u v + table P b v w) ∧
      (∀ u v, (entry P b (u,v)).val = table P b u v) ∧
      0 < F ∧ (1+1/340000)*F ≤ C ∧
      (∀ a : City (Node n), ∃ l, IsTour a l ∧ pathCost c a l a = C ∧
        (∀ a' l', IsTour a' l' → C ≤ pathCost c a' l' a') ∧
        ∀ e : Fin N ≃ City (Node n),
          let data := (matrixOrder e).map (entry P b)
          let out := (matrixOrder e).map (incidence a l)
          data.length = N^2 ∧ out.length = N^2 ∧
          (FiniteScan.tick decode)^[2 * N^2 + 2] (some (Turing.TM2.init 0 data)) =
            some (FiniteScan.terminal out) ∧
          FiniteScan.tick decode (some (FiniteScan.terminal out)) = none) ∧
      (∀ r, 1 ≤ r → r ≤ d →
        IsLeast {z : ℝ | ∃ w, StandardSOS.Feasible r w ∧ objective c (projection w) = z} F) ∧
      (∀ t, t < d →
        IsLeast {z : ℝ | ∃ w, Feasible t w ∧ objective c (projection w) = z} F) := by
  intro N
  letI : LinearOrder (City (Node n)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨P,b,hw,hmin,_,hsol⟩ := support_gap hd hsize
  obtain ⟨h₀,h₁,hs,htri⟩ := table_metric P b
  obtain ⟨hp,hg⟩ := ratio b hw
  refine ⟨city_card n,P,b,floorPrice n,optimumPrice b,h₀,h₁,hs,htri,fun _ _ => rfl,hp,hg,?_,?_,?_⟩
  · intro a
    obtain ⟨l,ht,hv,harcs,hbest⟩ := table_optimal P b hmin a
    refine ⟨l,ht,hv,hbest,?_⟩
    intro e data out
    have hl : (matrixOrder e).length = N^2 := (matrix_complete e).2.2
    refine ⟨(List.length_map _).trans hl,(List.length_map _).trans hl,?_⟩
    have h := run_entries P b harcs (matrixOrder e)
    rw [hl] at h
    exact h
  · intro r hr hrd
    obtain ⟨_,hy,he⟩ := hsol r hr hrd
    exact (table_minima P b hr hy he).1
  · intro t ht
    obtain ⟨_,hy,he⟩ := hsol (t+1) (by omega) ht
    exact (table_minima P b (by omega) hy he).2

#print axioms matrix_complete
#print axioms simultaneous
end
end XorTour
