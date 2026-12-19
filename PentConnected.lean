import PentLinks
import PentRigidity

/-!
# Connectivity of the walk on one pentagon

A cut that misses the walk cannot split a square or a triangle.
Only pentagon sides can be in the cut. The path omits at most three sides.
A proper cut needs four.
-/

namespace SquareAxes.Pent

open Finset FractionalCuts TourCertificate

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {p : Fin 5 → V}
    {x : V → V → ℝ} {a : I → Bool}
    {D : V ⊕ Fin 4 → Bool} {M : I → Bool}
variable [Fintype I] [DecidableEq I] [Fintype T]

/-- Each proper cut meets the walk after the replacement of the three triangles. -/
theorem walk_connected (h : OnePentagon v t p x)
    (hy : Mixed (squares v) (triangles t p) (expand p x))
    (L : Selection (squares v) (expand p x) a)
    (hr : L.root = .inl (p 2))
    (ht : ∀ i, L.r i = i → L.b i = L.c i →
      Terminal (squares v) (triangles t p) (expand p x) i (a i))
    (st : State (squares v) (expand p x) a D M) (z : Bool)
    (ha : ∀ i, L.r i = i → gap (squares v) a D i = false)
    (f : V → Bool) (hnc : PathSubtour.Nonconstant f) :
    ∃ u w, 0 < walk L t D M z u w ∧ f u ≠ f w := by
  by_contra! hf
  have hp (u w) (he : 0 < path p D u w) : f u = f w := by
    apply hf
    unfold walk
    omega
  have hd := local_of_state hy st
  have hn : 3 ≤ Fintype.card (V ⊕ Fin 4) := by
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  have hs : ∀ i j k, view v f i j = view v f i k := by
    apply L.constant_squares hy hn ht st z ha (extend p f) (square_walk_colors h hy L st z f hf)
    · intro u w hl hu
      by_contra he
      obtain ⟨hsmall,i,j,k,rfl,rfl⟩ := link_colors h hy L st z f hf hl he
      obtain ⟨hj,hk⟩ := hu.resolve_left (not_le_of_gt hsmall)
      exact he (hd.branch_colors f hp i j k hj hk)
    · intro l u w hl hu
      by_contra he
      obtain ⟨_,i,j,k,rfl,rfl⟩ := link_colors h hy L st z f hf hu he
      rw [branch_away hy L hr l i j] at hl
      contradiction
  have he : price x f = (cost (f ∘ p) : ℝ) / 2 := by
    apply h.price_on_pentagon
    intro u w hu hne
    by_cases hw : 1 ≤ x u w
    · exact (hne (hf _ _ (walk_unit h hy L D M z u w hw))).elim
    rcases h.support u w hu (lt_of_not_ge hw) with ⟨i,j,hij⟩ | ⟨i,j,k,_,rfl,rfl⟩ | hside
    · rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (hne (hs i j (next j))).elim
      · exact (hne (hs i (next j) j)).elim
    · exact (hne (original_colors h hy L st z f hf i j k)).elim
    exact hside
  have hc : (cost (f ∘ p) : ℝ) ≤ 3 := by exact_mod_cast hd.cost_bound f hp
  linarith [h.price_ge hnc]

#print axioms walk_connected

end SquareAxes.Pent
