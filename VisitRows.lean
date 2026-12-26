import VisitPack

/-!
# All eight requests at one repeated vertex

The two pins of the first walk are fixed. Its repeated vertex can
have one of these pins. The requested parity at this vertex then
determines which of the two later rows uses a single arm.
-/

namespace CutParityLaw.Six
open Finset RailBridge RailBridge.Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {x : V} {b : E → ℕ} {c : Fin 4 → ℕ}

open PathPair

variable [Fintype V] {p : Pattern} {M : E → ℕ}

/-- A connection on the ordinary vertices suffices for every request.
The first row has no price and can visit one vertex two times. -/
theorem visit_rows (hm : ∀ e, M e + b e = 2) (hM : Fills g a p M)
    (h : ∀ e ∈ border g {x}, b e = 1)
    (hx : loadCut g a b c {x} = 4) (hc : ∑ j, c j = 6)
    (hcut : Away g a b c x) (hev : ∀ S, Even (loadCut g a b c S))
    (hpin : (univ.filter fun j => a j = x).card ≤ 1)
    (hstar : (border g {x}).card + (univ.filter fun j => a j = x).card = 4) :
    Prescribes g a p M := by
  intro f hf
  obtain ⟨t,ht⟩ := patterns p f hf
  let r := t ∘ triple false
  have hr (i j) : parity (r i) j = layout p f false i j := ht _ _
  let s := pins (r 1) ((fun v => decide (v = x)) ∘ a)
  have hs : s ≤ (univ.filter fun j => a j = x).card := by
    simp only [s,pins,Function.comp_apply,decide_eq_true_eq,card_filter]
    refine sum_le_sum fun j _ => ?_
    split
    · exact (show ∀ b : Bool, b.toNat ≤ 1 by decide) _
    exact le_rfl
  let k := 2 - s
  let l := (border g {x}).card - k
  have hk : k ∈ Set.Icc 1 2 := by rw [Set.mem_Icc]; unfold k; omega
  have hl : l ∈ Set.Icc 1 2 := by rw [Set.mem_Icc]; unfold l k; omega
  have hsum : (border g {x}).card = k + l := by unfold l; have := hk.2; omega
  obtain ⟨d,A,B,R,hd,ha,hb,hR,hA,hdis,hb'⟩ := visit_pack
    (connected_mono hM.connected (subset_univ _)) h hx hc hcut hev hk hl hsum
  obtain ⟨D,hD,he⟩ := visit_repair hd hR hdis a (r 1) (A := A) (by
    change _ + s = 2
    unfold k at hA
    omega)
  let N (e) := (decide (e ∈ A)).toNat + (decide (e ∈ D)).toNat
  have hN (e) : N e + (decide (e ∈ B)).toNat ≤ b e := by
    have hle : (decide (e ∈ D)).toNat ≤ (decide (e ∈ R)).toNat := by
      by_cases h : e ∈ D <;> simp [h,show e ∈ D → e ∈ R from fun he => hD he]
    unfold N
    have := hb' e
    omega
  let W : Fin 3 → E → ℕ := ![M,N,fun e => b e - N e]
  have hw (e) : (∑ i, W i e) = 2 := by
    rw [Fin.sum_univ_three]
    change M e + N e + (b e - N e) = 2
    have := hN e
    have := hm e
    omega
  have h₀ (z) : Even (crossing g (W 0) z + pins (r 0) (z ∘ a)) := by
    have hp : pins (r 0) (z ∘ a) = pins p (z ∘ a) := by
      simp [pins,hr,layout,mask,triple]
    rw [hp]
    exact hM.even z
  refine ⟨r,W,hr,rfl,hw,fun i => ?_⟩
  fin_cases i
  · exact ⟨hM.connected,h₀⟩
  · refine ⟨connected_mono ha ?_,he⟩
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,by change 0 < N e; simp [N,he]⟩
  refine ⟨connected_mono hb ?_,fun z => third_parity hr W hw z (h₀ z) (he z)⟩
  intro e he'
  have hle := hN e
  simp [he'] at hle
  exact mem_filter.mpr ⟨mem_univ _,by change 0 < b e - N e; omega⟩

#print axioms visit_rows

end
end CutParityLaw.Six
