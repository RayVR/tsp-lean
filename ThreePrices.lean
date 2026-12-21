import SplitPaths

/-!
# Root prices from two even edge sets

The first test uses all three splits. Each other test omits one split.
The two samples with a split can use the same split.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

theorem root_tests_of_triples {L : (Fin 4 → ℝ) → Prop}
    (h : ∀ s : Fin 4, ∃ t : Fin 4, (s ≠ 0 → t ≠ 0 ∧ t ≠ s) ∧
      L (if s = 0 then omitState 0 else rootShare t t (2/3) 0)) : RootTests L := by
  constructor
  · obtain ⟨_,_,hl⟩ := h 0
    exact hl
  · intro i j hi hj hij
    have third : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
        ∃ s : Fin 4, s ≠ 0 ∧ ∀ t : Fin 4, t ≠ 0 → t ≠ s → t = i ∨ t = j := by decide
    obtain ⟨s,hs,ht⟩ := third i j hi hj hij
    obtain ⟨t,hn,hl⟩ := h s
    rw [if_neg hs] at hl
    rcases ht t (hn hs).1 (hn hs).2 with rfl|rfl
    · refine ⟨2/3,0,by norm_num,le_rfl,by norm_num,?_⟩
      convert hl using 1
      ext k
      simp [rootShare]
    · refine ⟨0,2/3,le_rfl,by norm_num,by norm_num,?_⟩
      convert hl using 1
      ext k
      simp [rootShare]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

/-- Two even sets give all three samples. One separation is sufficient for each mark.
For the split sum, each color must connect its incident vertices before root deletion.
For each other test, one color in the first sample can have no path between the two selected vertices. -/
theorem prices_of_triples (hg : Quartic g) {e : Fin 4 → E} (he : Ports g e)
    (h : ∀ A B : V → E, (∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v) →
      ∀ s : Fin 4, ∃ x : Fin 3 → E → Bool,
        Parity g (x 0) ∧ Parity g (x 1) ∧ (∀ d, x 2 d = (x 0 d ^^ x 1 d)) ∧
        (∀ v, x 0 (A v) ≠ x 0 (B v) ∨ x 1 (A v) ≠ x 1 (B v)) ∧
        (if s = 0 then
          cutState (x 0 ∘ e) = 1 ∧ cutState (x 1 ∘ e) = 2 ∧
          (∀ i c (f : Option V → Bool), PairRank.Flat g (color (x i) c) f →
            ∀ u v : V, (∃ d ∈ star g (some u), x i d = c) →
              (∃ d ∈ star g (some v), x i d = c) → f (some u) = f (some v))
        else
          cutState (x 0 ∘ e) = 0 ∧ cutState (x 1 ∘ e) ≠ 0 ∧ cutState (x 1 ∘ e) ≠ s ∧
          ∃ (a b : V) (k : Bool),
            (∀ i v c, (c = x i (A v) ∨ c = x i (B v)) →
              ∀ f : V → Bool, PairRank.Flat (interior g a) (color (x i) c) f →
                f v = f a ∨ f v = f b) ∧
            (∀ i c, (i,c) ≠ ((0 : Fin 3),k) → ∀ f : V → Bool,
              PairRank.Flat (interior g a) (color (x i) c) f → f a = f b))) :
    OpenPrices g := by
  apply prices_at_ports hg he
  intro A B C hm
  apply root_tests_of_triples
  intro s
  obtain ⟨x,h₀,h₁,hx,hd,hr⟩ := h A B (fun v => ⟨(hm v).1,(hm v).2.1,(hm v).2.2.2.1⟩) s
  have hrank : ∃ a, ColorRank (interior g a) (fun _ => 1/3) x := by
    by_cases hs : s = 0
    · rw [if_pos hs] at hr
      obtain ⟨a,ha⟩ := split_paths hg he h₀ h₁ hx hr.1 hr.2.1 hr.2.2
      refine ⟨a,three_rank a a A B hx hd ?_ false (fun _ _ _ _ _ => rfl)⟩
      intro i v c hcol f hf
      apply Or.inl
      apply ha i c f hf v
      rcases hcol with rfl|rfl
      · exact ⟨A v,(hm v).1,rfl⟩
      · exact ⟨B v,(hm v).2.1,rfl⟩
    · rw [if_neg hs] at hr
      obtain ⟨a,b,k,hc,hab⟩ := hr.2.2.2
      exact ⟨a,three_rank a b A B hx hd hc k hab⟩
  obtain ⟨a,ha⟩ := hrank
  refine ⟨cutState (x 1 ∘ e),fun hs => ?_,a,Fin 3,inferInstance,fun _ => 1/3,x,
    fun _ => by norm_num,by norm_num [Fin.sum_univ_three],parity_three h₀ h₁ hx,
    ColorRank.edge hg a ha,?_,?_,?_⟩
  · rw [if_neg hs] at hr
    exact ⟨hr.2.1,hr.2.2.1⟩
  · intro v
    have hn : ¬ (x 0 (A v) = x 0 (B v) ∧ x 1 (A v) = x 1 (B v)) :=
      fun q => (hd v).elim (fun h' => h' q.1) (fun h' => h' q.2)
    rw [three_sep hx,if_neg hn]
  · intro v
    rw [three_sep hx]
    split <;> norm_num
  · intro u
    rw [Fin.sum_univ_three]
    by_cases hs : s = 0
    · rw [if_pos hs] at hr ⊢
      rw [hr.1,hr.2.1,(three_states hx e).1 hr.1 hr.2.1]
      unfold omitState
      split_ifs <;> first | norm_num; done | omega
    · rw [if_neg hs] at hr ⊢
      rw [hr.1,(three_states hx e).2 hr.1]
      simp only [rootShare,eq_comm (a := u)]
      split_ifs <;> norm_num

#print axioms root_tests_of_triples
#print axioms prices_of_triples
end
end RailBridge.Paired
