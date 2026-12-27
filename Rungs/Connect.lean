import Rungs.Flat

/-!
# Even rows remain connected after the exceptional pair splits
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}
    {O P : Finset E} {b : E → Bool} {f : City V → Bool}

theorem outside {d : E} (hg : Core g) (hm : Perfect g M) (hd : d ∈ M)
    (hf : ∀ i, i ≠ d → Flat f (rows g t M ∅ {d} i (b i)))
    {c : Bool} (hc : ∀ x ∉ endsOf g d, ∀ j, f (x,j) = c)
    (q : City V → 𝔽) (hq : ∀ x, f x = c → q x = 0) (e : E) (he : e ≠ d) :
    parity q (rows g t M ∅ {d} e (b e)) = 0 := by
  have hz (x : V) (hx : x ∉ endsOf g d) (j : 𝔽) : q (x,j) = 0 := hq _ (hc _ hx j)
  by_cases h : e ∈ M
  · have hs (x : V) (hx : x ∈ endsOf g e) : diff q x = 0 := by
      have hn : x ∉ endsOf g d := fun hh => he (hm.pair_eq h hd hx hh)
      simp [diff,hz x hn]
    simp [rows,h,square_sum,hs _ (show (g e).1 ∈ endsOf g e by simp [endsOf]),
      hs _ (show (g e).2 ∈ endsOf g e by simp [endsOf])]
  have hh : f ((g e).1,bit (b e)) = f ((g e).2,bit (b e) + t e) := by
    simpa [rows,h,single,rail] using hf e he (false,false)
  have hu : f ((g e).1,bit (b e)) = c := by
    by_cases hx : (g e).1 ∈ endsOf g d
    · exact hh.trans (hc _ (fun hy => he (hg.simple hx hy)) _)
    exact hc _ hx _
  simp [rows,h,single_sum,hq _ hu,hq _ (hh.symm.trans hu)]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem four_ends {u v : V} (huv : u ≠ v) (c : Bool)
    (h : ∀ q : City V → 𝔽, (∀ x, f x = c → q x = 0) → diff q u + diff q v = 0) :
    Level f u ∧ Level f v := by
  have hh (x : City V) (hx : f x ≠ c) :
      diff (fun y => if y = x then 1 else 0) u +
        diff (fun y => if y = x then 1 else 0) v = 0 := by
    apply h
    intro y hy
    exact if_neg (show y ≠ x from fun he => hx (he ▸ hy))
  have he : f (u,0) = c ∧ f (u,1) = c ∧ f (v,0) = c ∧ f (v,1) = c := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      apply Classical.byContradiction
      intro hn
      have := hh _ hn
      simp [diff,huv,Ne.symm huv] at this
  exact ⟨level_of_eq (he.1.trans he.2.1.symm),level_of_eq (he.2.2.1.trans he.2.2.2.symm)⟩

theorem connected_rows (hg : Core g) (hm : Perfect g M)
    (hc : Connected g Oᶜ) (hs : Safe g M O P)
    (hp : ∀ q, (∑ i, parity q (rows g t M O P i (b i))) = 0)
    (hf : ∀ i, Flat f (rows g t M O P i (b i))) :
    ∀ x y, f x = f y := by
  apply flat_all hf hc
  rcases hs with h|⟨rfl,d,hd,rfl,hu⟩
  · intro x
    exact flat_match hm hf x (fun e _ _ => (em (e ∈ P)).imp (fun h' => h h') Or.inl)
  by_cases hb : b d = false
  · intro x
    refine flat_match hm hf x (fun e _ _ => Or.inr ?_)
    exact or_iff_not_imp_left.mpr fun he => (mem_singleton.mp (not_not.mp he)).symm ▸ hb
  obtain ⟨c,hc'⟩ := flat_rest hm (fun i _ => hf i) hu
  have hh : Level f (g d).1 ∧ Level f (g d).2 := by
    refine four_ends (hg.loopless d) c (fun q hq => ?_)
    have h := hp q
    rw [Fintype.sum_eq_single d (outside hg hm hd (fun i _ => hf i) hc' q hq)] at h
    simpa [rows,hd,square_sum,show b d = true by simpa using hb] using h
  intro x
  by_cases hx : x ∈ endsOf g d
  · rcases mem_insert.mp hx with rfl|he
    · exact hh.1
    exact (mem_singleton.mp he).symm ▸ hh.2
  exact fun i => (hc' _ hx i).trans (hc' _ hx 0).symm

#print axioms connected_rows

end
end RailBridge.Rungs
