import ColorBoundaries
import LevelPrices
import OddLaw

/-!
# A price test from two families of circuits

Give weights to the components of the free edges at each price threshold.
Charge the uncovered fraction only for circuits that can occur together.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V} {w : E → ℝ} {C : Option V → (E → Bool) → ℝ}
    {I : Type} [Fintype I] {p : I → ℝ} {x : I → E → Bool}

/-- A representative of each free part suffices for the rank bound. -/
theorem level_circuit_rank (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (o : V) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hx : ∀ i, Parity g (x i)) (a : V → E) (ha : ∀ v, a v ∈ star g (some v))
    (m : V → ℝ)
    (hm : ∀ v, (∑ i, if ∀ e ∈ star g (some v), x i e = x i (a v) then p i else 0) ≤ m v)
    (P : Finset E) (f : I × Bool → V → V)
    (hf : ∀ i e, e ∈ color (x i.1) i.2 ∨ e ∉ P →
      f i (interior g o e).1 = f i (interior g o e).2)
    (hc : let Q := clusters (interior g o) (univ \ P) univ
      ∀ r : Finset V → V, (∀ B ∈ Q.parts, r B ∈ B) →
      ∃ z : Finset V → ℝ, (∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1) ∧
        CircuitPackingBound g Q z (2 + P.card / 6 -
          ∑ B ∈ Q.parts, (2 * z B + (1 - z B) * m (r B)))) :
    (∑ i, p i.1 * (((univ.image (f i)).card - 1 : ℕ) : ℝ)) ≤ ∑ _ ∈ P, (1:ℝ)/6 := by
  let Q := clusters (interior g o) (univ \ P) univ
  have hsel (B : Finset V) : ∃ v : V, B ∈ Q.parts → v ∈ B := by
    by_cases hb : B ∈ Q.parts
    · obtain ⟨v,hv⟩ := Q.nonempty_of_mem_parts hb
      exact ⟨v,fun _ => hv⟩
    exact ⟨o,fun he => (hb he).elim⟩
  choose r hr using hsel
  obtain ⟨z,hz,hcover⟩ := hc r hr
  have hq (i) (B) (hb : B ∈ Q.parts) (v) (hv : v ∈ B) : f i v = f i (r B) := by
    have hj := (mem_clusters.mp hb).2.2.1 v hv (r B) (hr B hb)
    have hh := hj (fun u => decide (f i u = f i (r B))) fun e he =>
      congrArg (fun y => decide (y = f i (r B))) (hf i e (.inr
        (mem_sdiff.mp (mem_inter.mp he).1).2))
    simpa using hh
  have ht := rank_of_circuit_weights hg hl o hp hs hx a ha
    m hm hz hcover f
    (fun i e he => hf i e (.inl he)) hq
  refine ht.trans ?_
  rw [sum_const,nsmul_eq_mul,sub_le_iff_le_add,add_comm]
  rw [show (P.card : ℝ) * (1/6) = P.card / 6 by ring]
  rw [add_comm ((P.card : ℝ) / 6) 2, sub_add_eq_add_sub, sub_le_iff_le_add, add_le_add_iff_left]
#print axioms level_circuit_rank

/-- The weights may vary with the price level. -/
theorem circuit_packing_reply (h4 : 4 ≤ Fintype.card (Option V)) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hc : SixCuts g)
    (hw : ∀ d, 0 ≤ w d) (hC : ∀ v, StarPrice (star g v) (C v)) (h0 : C none = fun _ => 0)
    (o : V)
    (hcost : ∀ t : ℝ, 0 ≤ t →
      let P := univ.filter (fun e => t < w e)
      let Q := clusters (interior g o) (univ \ P) univ
      CircuitCuts g none 20 1 ∨
        ∃ z : Finset V → ℝ, (∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1) ∧
          CircuitPackingBound g Q z (2 + P.card / 6 -
            ∑ B ∈ Q.parts, (2 * z B + (1 - z B) * (1/6)))) :
    PriceReply g none w C := by
  obtain ⟨r,hi,he⟩ := number_star _ (hg.degree none)
  have hr : Ports g r := ⟨hi,he⟩
  have paid (A B F : V → E)
      (h : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ F v ∈ star g (some v) ∧
        A v ≠ B v ∧ A v ≠ F v ∧ B v ≠ F v) :
      RootTests (PaidLaw g A B F r w) := by
    have law (s : Fin 4) : PaidLaw g A B F r w
        (if s = 0 then omitState 0 else rootShare s 0 (2/3) 0) := by
      obtain ⟨J,hJ,q,y,hq,ht,hy,hm,hu,hs,hmono,_⟩ :=
        odd_response hg hl hc h4 (fun v => ⟨(h v).1,(h v).2.1,(h v).2.2.2.1⟩) hr s
      obtain ⟨H,hH,hpaid⟩ := repair_levels (x := y) hg o hq hw (by
        rintro t ht' P rfl f hf
        rcases hcost t ht' with hcuts|hpack
        · obtain ⟨r',hr',hm'⟩ := boundary_representatives
            (clusters (interior g o) (univ \ univ.filter fun e => t < w e) univ)
            o none (K := 20) (by simp) (fun _ => 1/6) (by norm_num) (by simp) (by norm_num)
          exact level_boundary_rank hg hl hcuts (by decide) o hq ht hy A (fun v => (h v).1)
            (fun _ => 1/6) hmono _ f hf r' hr' hm'
        exact level_circuit_rank hg hl o hq ht hy A (fun v => (h v).1) (fun _ => 1/6) hmono
          _ f hf (fun _ _ => hpack))
      exact ⟨J,hJ,q,y,H,hq,ht,hy,hH,hpaid,fun v => (hm v).ge,
        fun v => hu v _ (h v).1 _ (h v).2.2.1,fun k => by rw [ite_apply]; exact hs k⟩
    refine ⟨law 0,fun i j hi _ _ => ⟨2/3,0,by norm_num,le_rfl,add_zero _,?_⟩⟩
    have heq : rootShare i j (2/3) 0 = rootShare i 0 (2/3) 0 := by ext; simp [rootShare]
    rw [heq]
    simpa [hi] using law i
  obtain ⟨P,hP,hout⟩ := prices_of_paid hg hr (fun v => hC (some v)) paid
  refine ⟨P,hP,fun y hy => ?_⟩
  obtain ⟨z,H,hz,hz',hH,hu⟩ := hout y hy
  exact ⟨z,H,hz,hz',fun b => away_of_interior (hH o b),by simpa [Fintype.sum_option,h0] using hu⟩

#print axioms circuit_packing_reply

omit [Fintype E] [DecidableEq E] in
/-- A fractional cover has zero deficit on each family. -/
theorem CircuitPackingBound.of_cover {Q : Finpartition (univ : Finset V)}
    {z : Finset V → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hcover : ∀ X, Circuit g X → 1 ≤ ∑ B ∈ ((vertices g X).eraseNone.image Q.part), z B) :
    CircuitPackingBound g Q z s := by
  refine fun J X hX _ _ => le_trans ?_ hs
  exact sum_nonpos fun b _ => sum_nonpos fun j hj => sub_nonpos.mpr (hcover _ (hX b j hj).1)

end
end RailBridge.Paired
