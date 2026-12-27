import Rungs.OpenEnds
import Rungs.Connect

/-!
# Connectivity after removal of one or two rails
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}
    {O P : Finset E} {b : E → Bool} {f : City V → Bool}

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem force_levels {u v : V} (hn : u ≠ v) (s : 𝔽) (z a : Bool)
    (hl : a = false → f (u,0) = f (u,1))
    (hr : a ≠ z → f (v,0) = f (v,1))
    (c : Bool) (h : ∀ q, (∀ x, f x = c → q x = 0) →
      parity q (square (u,v) s false z a) = 0) : Level f u ∧ Level f v := by
  let q (w : V) (x : City V) := if x.1 = w then bit (f x) + bit c else 0
  have hq (w) := h (q w) (by intro x hx; simp [q,hx,twice])
  have hd (w) : diff (q w) w = bit (f (w,0)) + bit (f (w,1)) := by
    simp only [diff,q,if_true]
    rw [add_add_add_comm,twice,add_zero]
  have hx : diff (q u) v = 0 := by simp [q,diff,Ne.symm hn]
  have hy : diff (q v) u = 0 := by simp [q,diff,hn]
  have hh : ∀ b b', bit b + bit b' = 0 → b = b' := by decide
  constructor
  · apply level_of_eq
    by_cases ha : a = false
    · exact hl ha
    apply hh
    simpa [square_sum,hx,hd,show a = true by simpa using ha] using hq u
  apply level_of_eq
  by_cases ha : a = z
  · apply hh
    simpa [square_sum,hy,hd,ha] using hq v
  exact hr ha

theorem open_matched (hg : Core g) (hm : Perfect g M)
    {d : E} (hd : d ∈ M) (hu : UniformOn g (endsOf g d)ᶜ) (hP : P ⊆ {d})
    (hp : ∀ q, (∑ i, parity q (rows g t M ∅ P i (b i))) = 0)
    (hf : ∀ i, i ≠ d → Flat f (rows g t M ∅ P i (b i)))
    (hl : b d = false → f ((g d).1,0) = f ((g d).1,1))
    (hr : b d ≠ decide (d ∈ P) → f ((g d).2,0) = f ((g d).2,1)) :
    ∀ x y, f x = f y := by
  have he (i : E) (hi : i ≠ d) : rows g t M ∅ P i (b i) = rows g t M ∅ {d} i (b i) := by
    have hn : i ∉ P := fun h => hi (mem_singleton.mp (hP h))
    simp [rows,hi,hn]
  have hf' (i) (hi : i ≠ d) : Flat f (rows g t M ∅ {d} i (b i)) := he i hi ▸ hf i hi
  obtain ⟨c,hc⟩ := flat_rest hm hf' hu
  have hh : Level f (g d).1 ∧ Level f (g d).2 := by
    refine force_levels (hg.loopless d) (t d) _ _ hl hr c (fun q hq => ?_)
    have h := hp q
    rw [Fintype.sum_eq_single d (by
      intro i hi
      rw [he i hi]
      exact outside hg hm hd hf' hc q hq _ hi)] at h
    simpa [rows,hd] using h
  have hlev (x : V) : Level f x := by
    by_cases hx : x ∈ endsOf g d
    · rcases mem_insert.mp hx with rfl|he'
      · exact hh.1
      exact (mem_singleton.mp he').symm ▸ hh.2
    exact fun i => (hc _ hx i).trans (hc _ hx 0).symm
  have hrest := hg.connected_without d (fun x => f (x,0)) (fun i hi =>
    flat_link i (hf i (by simpa using hi)) (by simp) (hlev _) (hlev _))
  rintro ⟨x,i⟩ ⟨y,j⟩
  exact (hlev x i).trans ((hrest x y).trans (hlev y j).symm)

theorem open_single (hg : Core g) (hm : Perfect g M)
    {d : E} (hd : d ∉ M) (hs : Safe g M ∅ P)
    (hp : ∀ q, (∑ i, parity q (rows g t M ∅ P i (b i))) = 0)
    (hf : ∀ i, i ≠ d → Flat f (rows g t M ∅ P i (b i))) :
    ∀ x y, f x = f y := by
  apply connected_rows hg hm (by simpa using hg.connected) hs hp
  intro e
  by_cases he : e = d
  · subst e
    have h := hp (bit ∘ f)
    rw [Fintype.sum_eq_single d (by
      intro i hi
      apply sum_eq_zero
      intro j _
      simp only [Function.comp_apply,hf i hi j,twice])] at h
    rw [rows,if_neg hd,single_sum] at h
    have ht : ∀ a b, bit a + bit b = 0 → a = b := by decide
    have hv := ht _ _ h
    rintro ⟨_|_,_|_⟩ <;> simp [rows,hd,single,loop,rail,hv]
  exact hf _ he

#print axioms open_matched
#print axioms open_single

end
end RailBridge.Rungs
