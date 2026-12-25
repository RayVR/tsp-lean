import CycleAllowance
import SimpleCoverLift

/-!
# The cost of prescribed copies of a Hamiltonian cycle

For m walks, allow B uses on each cycle edge and max(B, 2m − 2B)
on each square edge. This gives the exact edge budget B on the input.
-/

namespace RailBridge.Join

open Finset FractionalCuts Subdivision

private theorem transfer {W E F : Type} [Fintype E] [Fintype F]
    (g : E → W × W) (h : F → W × W) (a : E → Bool) (b : F → Bool)
    (he : ∀ w : Bool × Sym2 W → ℝ,
      (∑ e, w (a e,s((g e).1,(g e).2))) = ∑ f, w (b f,s((h f).1,(h f).2)))
    (m B D : ℕ)
    (hw : ∃ x : Fin m → E → ℕ, (∀ e, (∑ j, x j e) ≤ if a e then B else D) ∧
      ∀ j z, PathSubtour.Nonconstant z →
        let n := ∑ e, if z (g e).1 ≠ z (g e).2 then x j e else 0
        2 ≤ n ∧ Even n) :
    ∃ y : Fin m → F → ℕ, (∀ f, (∑ j, y j f) ≤ if b f then B else D) ∧
      ∀ j z, PathSubtour.Nonconstant z →
        let n := ∑ f, if z (h f).1 ≠ z (h f).2 then y j f else 0
        2 ≤ n ∧ Even n := by
  obtain ⟨t,ht⟩ := match_totals (a := fun f => (b f,s((h f).1,(h f).2)))
    (b := fun e => (a e,s((g e).1,(g e).2))) (fun w => (he w).symm)
  obtain ⟨x,hb,hx⟩ := hw
  refine ⟨fun j f => x j (t f),fun f => ?_,fun j z hz => ?_⟩
  · rw [← (show a (t f) = b f from congrArg Prod.fst (ht f))]
    exact hb _
  have hc : (∑ f, if z (h f).1 ≠ z (h f).2 then x j (t f) else 0) =
      ∑ e, if z (g e).1 ≠ z (g e).2 then x j e else 0 := by
    rw [← t.sum_comp (fun e => if z (g e).1 ≠ z (g e).2 then x j e else 0)]
    refine sum_congr rfl fun f _ => ?_
    have heq : s((g (t f)).1,(g (t f)).2) = s((h f).1,(h f).2) :=
      congrArg Prod.snd (ht f)
    rcases Sym2.eq_iff.mp heq with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> simp only [hu,hv,ne_comm]
  simpa only [hc] using hx j z hz

/-- At m = 3k − r and B = 2k − r, the larger allowance is 2k.
The residual walks thus leave capacity for r copies of H. -/
theorem prescribed_cycle_iff {V : Type} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hd : ∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H S : Equiv.Perm W)
        (y : W → W → ℝ) (a : W → Fin 4),
      Fintype.card W = 8 * Fintype.card V ∧ SubtourFeasible y ∧
      (∀ i j, y i j = 0 ∨ y i j = 1 / 2) ∧
      (∀ f : W → Bool, (∀ u, f u = f (H u)) → ∀ u v, f u = f v) ∧
      (∀ u, S (S (S (S u))) = u ∧ S (S u) ≠ u) ∧
      (∀ u, a (H u) = a u + 1 ∧ a (S u) = a u + 1) ∧
      (∀ c, (∀ i j, c i j = c j i) →
        objective c y = (∑ u, (c u (H u) + c u (S u))) / 2) ∧
      ∀ m B : ℕ, m ≤ 2 * B →
        (WalkPacking x m (2 * B) ↔
          ∃ f : Fin m → W × Bool → ℕ,
            (∀ e, (∑ j, f j e) ≤ if e.2 then B else max B (2 * m - 2 * B)) ∧
            ∀ j z, PathSubtour.Nonconstant z →
              let n := ∑ e : W × Bool,
                if z e.1 ≠ z (if e.2 then H e.1 else S e.1) then f j e else 0
              2 ≤ n ∧ Even n) := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨R,hR,hs,hv⟩ := half_support_single_rotation hx hd
  obtain ⟨t,ht,hG,hy,hu,_⟩ := compact_rotation R hR (rotation_cut hx R hv)
  obtain ⟨H,S,a,hH,hS,ha,hHS⟩ := compact_circuits hs ht
  let d := fun e : V × Bool => (e.1,(R e).1)
  let W := Σ _ : V, CompactVertex
  let G := expansion d t (fun _ => CompactVertex) (fun _ => Fin 14)
    (fun _ => compactEdge) (fun _ => compactPort)
  let p := Sum.elim (fun _ : V × Bool => true) (fun e : (Σ _ : V, Fin 14) => visitStep e.2)
  let g := fun e : W × Bool => (e.1, if e.2 then H e.1 else S e.1)
  refine ⟨W,inferInstance,inferInstance,H,S,graphPoint 4 G,a,?_,hy,hu,hH,hS,
    fun u => ⟨(ha u).1,(ha u).2.1⟩,?_,?_⟩
  · simp [W,CompactVertex]
    ring
  · intro c hc
    rw [graphPoint_cost 4 G c hc, hHS (fun _ => c) (fun _ => hc)]
    norm_num
    ring
  have he (w : Bool × Sym2 W → ℝ) :
      (∑ e, w (p e,s((G e).1,(G e).2))) = ∑ e, w (e.2,s((g e).1,(g e).2)) := by
    have h := hHS (fun k i j => w (k,s(i,j))) (fun k _ _ => congrArg (fun z => w (k,z)) Sym2.eq_swap)
    simpa only [Fintype.sum_prod_type,Fintype.sum_bool,g,if_true,if_false,
      Bool.false_eq_true] using h
  intro m B hm
  refine (half_edge_loads hx d hR hv).trans ((expanded_allowance hm d hR t hG).trans ?_)
  exact ⟨transfer G g p Prod.snd he m B _,
    transfer g G Prod.snd p (fun w => (he w).symm) m B _⟩

#print axioms prescribed_cycle_iff

end RailBridge.Join
