import StableTrees.Boundary

/-!
# Fill a cycle by deletion and the link of a vertex

The size of a face is its cardinality. Thus a cycle of size zero can contain the empty face.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

variable {E : Type} {P Q : Finset E → Prop} {n k : ℕ} {c d : Chains E}

def Supported (P : Finset E → Prop) (n : ℕ) (c : Chains E) :=
  ∀ S, c S ≠ 0 → P S ∧ S.card = n

theorem Supported.add (hc : Supported P n c) (hd : Supported P n d) :
    Supported P n (c + d) := by
  intro S h
  by_cases he : c S = 0
  · exact hd S (by simpa [he] using h)
  exact hc S he

theorem Supported.mono (hc : Supported P n c) (h : ∀ S, P S → Q S) :
    Supported Q n c := fun S hs => ⟨h S (hc S hs).1, (hc S hs).2⟩

variable [DecidableEq E]

theorem Supported.cone {v : E} (hc : Supported P n c)
    (h : ∀ S, P S → v ∉ S → Q (insert v S)) :
    Supported Q (n+1) (StableTrees.cone v c) := by
  intro S hs
  by_cases hv : v ∈ S
  · obtain ⟨hp,he⟩ := hc (S.erase v) (by simpa [StableTrees.cone,hv] using hs)
    exact ⟨by simpa [insert_erase hv] using h _ hp (not_mem_erase _ _),
      by rw [← he, card_erase_of_mem hv]; have := card_pos.mpr ⟨v,hv⟩; omega⟩
  simp [StableTrees.cone,hv] at hs

variable [Fintype E]

def Fills (P : Finset E → Prop) (k : ℕ) :=
  ∀ n : ℕ, n < k → ∀ c : Chains E, Supported P n c → bd c = 0 →
    ∃ d, Supported P (n+1) d ∧ bd d = c

theorem Fills.mono (h : Fills P k) (hn : n ≤ k) : Fills P n :=
  fun _ hlt => h _ (hlt.trans_le hn)

theorem fills_zero (P : Finset E → Prop) : Fills P 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem fills_cone (v : E) (h : ∀ S, P S → v ∉ S → P (insert v S)) : Fills P k := by
  intro n _ c hc h0
  refine ⟨cone v c,hc.cone h,?_⟩
  simpa [h0,show cone v 0 = (0 : Chains E) by ext; simp [cone]] using bd_cone v c

/-- First fill the link. The remaining cycle omits the specified vertex. -/
theorem fills_step (v : E)
    (hdel : Fills (fun S => P S ∧ v ∉ S) k)
    (hlink : Fills (fun S => P (insert v S) ∧ v ∉ S) (k-1))
    (hsub : ∀ S, P (insert v S) → P S) : Fills P k := by
  rintro (_|n) hn c hc h0
  · have hs : Supported (fun S => P S ∧ v ∉ S) 0 c := by
      intro S hS
      obtain ⟨hp,he⟩ := hc S hS
      exact ⟨⟨hp,by simp [card_eq_zero.mp he]⟩,he⟩
    obtain ⟨d,hd,hbd⟩ := hdel _ hn _ hs h0
    exact ⟨d,hd.mono fun _ h => h.1,hbd⟩
  have hs : Supported (fun S => P (insert v S) ∧ v ∉ S) n (atVertex v c) := by
    intro S hS
    by_cases hv : v ∈ S
    · simp [atVertex,hv] at hS
    obtain ⟨hp,he⟩ := hc (insert v S) (by simpa [atVertex,hv] using hS)
    rw [card_insert_of_not_mem hv] at he
    exact ⟨⟨hp,hv⟩,by omega⟩
  have h0' : bd (atVertex v c) = 0 := by
    rw [bd_at,h0]
    funext S
    simp [atVertex]
  obtain ⟨d,hd,hbd⟩ := hlink n (by omega) _ hs h0'
  have hh : bd (cone v d) = d + cone v (atVertex v c) := by
    have q := bd_cone v d
    rw [hbd] at q
    calc
      _ = (bd (cone v d) + cone v (atVertex v c)) + cone v (atVertex v c) := by
        funext S
        simp [add_assoc,CharTwo.add_self_eq_zero]
      _ = _ := congrArg (· + cone v (atVertex v c)) q
  have hres : Supported (fun S => P S ∧ v ∉ S) (n+1) (c + bd (cone v d)) := by
    have hs' : Supported P (n+1) (cone v (atVertex v c)) :=
      hs.cone fun _ h _ => h.1
    rw [hh]
    have hz := hc.add ((hd.mono fun _ h => hsub _ h.1).add hs')
    intro S hS
    obtain ⟨hp,he⟩ := hz _ hS
    refine ⟨⟨hp,fun hv => ?_⟩,he⟩
    have hd0 : d S = 0 := Classical.byContradiction fun h => (hd S h).1.2 hv
    simp [cone,atVertex,hv,insert_erase hv,hd0,CharTwo.add_self_eq_zero] at hS
  obtain ⟨f,hf,hbf⟩ := hdel _ hn _ hres (by rw [bd_add,bd_bd,h0,add_zero])
  refine ⟨f+cone v d,(hf.mono fun _ h => h.1).add (hd.cone fun _ h _ => h.1),?_⟩
  rw [bd_add,hbf,add_assoc]
  funext S
  simp [CharTwo.add_self_eq_zero]


end
end RailBridge.StableTrees
