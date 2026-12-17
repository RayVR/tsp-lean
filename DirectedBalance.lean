import DirectedNetwork
import BlockFlux
import DirectedFlux

/-!
Global integral flux determines each row difference and each child flux.
-/

namespace DirectedGap

open Finset

variable {V E : Type} {r : ℕ}

/-- A flow has the specified net value between the two outer ends. -/
def Flow [Fintype E] (g : E → Ends V × Ends V) (z : E → ℕ) (D : ℤ) : Prop :=
  ∀ x, flux g z x = D *
    ((if x (.inl false) then 1 else 0) - (if x (.inl true) then 1 else 0))

private theorem path_same_converse (a b : Fin (r+1) → ℕ) (D : ℤ)
    (h : ∀ (s t : ℤ) (x : Fin r → ℤ),
      (s = 0 ∨ s = 1) → (t = 0 ∨ t = 1) → (∀ i, x i = 0 ∨ x i = 1) →
      pathFlux a s t x - pathFlux b s t x = D * (s-t)) :
    ∀ j, (a j : ℤ)-b j = D := by
  have hzero : (a 0 : ℤ)-b 0 = D := by
    have hv := h 1 0 0 (Or.inr rfl) (Or.inl rfl) (fun _ => Or.inl rfl)
    rw [pathFlux_eq,pathFlux_eq] at hv
    simp at hv
    exact hv
  have hstep (i : Fin r) :
      (a i.castSucc : ℤ)-a i.succ = (b i.castSucc : ℤ)-b i.succ := by
    let e : Fin r → ℤ := fun k => if k = i then 1 else 0
    have he : ∀ k, e k = 0 ∨ e k = 1 := fun k => by
      dsimp [e]
      split_ifs <;> simp
    have hv := h 0 0 e (Or.inl rfl) (Or.inl rfl) he
    rw [pathFlux_eq,pathFlux_eq] at hv
    simp [e] at hv
    linarith
  intro j
  refine Fin.induction hzero (fun i hi => ?_) j
  have hs := hstep i
  linarith

private theorem circle_same_converse [NeZero r] (a b : Fin r → ℕ)
    (h : ∀ x : Fin r → ℤ, (∀ i, x i = 0 ∨ x i = 1) →
      (∑ j, (a j : ℤ)*(x j-x (j+1))) -
        (∑ j, (b j : ℤ)*(x j-x (j+1))) = 0) :
    ∃ D : ℤ, ∀ j, (a j : ℤ)-b j = D := by
  have hstep (i : Fin r) :
      (a (i-1) : ℤ)-a i = (b (i-1) : ℤ)-b i := by
    let e : Fin r → ℤ := fun k => if k = i then 1 else 0
    have he : ∀ k, e k = 0 ∨ e k = 1 := fun k => by
      dsimp [e]
      split_ifs <;> simp
    have hv := h e he
    rw [circleFlux_eq,circleFlux_eq] at hv
    simp [e] at hv
    linarith
  refine ⟨(a 0 : ℤ)-b 0,?_⟩
  have hn : ∀ n : ℕ, (a (n : Fin r) : ℤ)-b (n : Fin r) = (a 0 : ℤ)-b 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : ((n+1 : ℕ) : Fin r)-1 = (n : Fin r) := by
        rw [Nat.cast_succ,add_sub_cancel_right]
      have hs := hstep ((n+1 : ℕ) : Fin r)
      rw [heq] at hs
      linarith
  intro j
  simpa using hn j.val

/-- The leaf flow determines each row difference. -/
theorem rows_flow_converse (z : Step r → ℕ) (D : ℤ)
    (h : Flow (rows (fun i _ => i)) z D) :
    ∀ j, (z (false,j) : ℤ)-z (true,j) = D := by
  apply path_same_converse (fun j => z (false,j)) (fun j => z (true,j)) D
  intro s t X hs ht hX
  let x : Ends (Fin r) → Bool
    | .inl false => s = 1
    | .inl true => t = 1
    | .inr i => X i = 1
  have hv := h x
  rw [rows_flux] at hv
  have hs' : (if decide (s = 1) = true then (1:ℤ) else 0) = s := by
    rcases hs with rfl | rfl <;> simp
  have ht' : (if decide (t = 1) = true then (1:ℤ) else 0) = t := by
    rcases ht with rfl | rfl <;> simp
  have hX' : (fun i => if decide (X i = 1) = true then (1:ℤ) else 0) = X := by
    funext i
    rcases hX i with h | h <;> simp [h]
  simpa only [x,hs',ht',hX'] using hv

/-- The top row counts give the flow of each child. -/
theorem block_flow_converse [Fintype E] (g : E → Ends V × Ends V)
    (z : Bundle r E → ℕ) (D : ℤ) (h : Flow (block g) z D) :
    (∀ j, (z (.inl (false,j)) : ℤ)-z (.inl (true,j)) = D) ∧
      ∀ i, Flow g (fun e => z (.inr (i,e)))
        ((z (.inl (false,i.castSucc)) : ℤ)-z (.inl (false,i.succ))) := by
  let A : Fin (r+1) → ℕ := fun j => z (.inl (false,j))
  let B : Fin (r+1) → ℕ := fun j => z (.inl (true,j))
  have htop : ∀ j, (A j : ℤ)-B j = D := by
    apply path_same_converse A B D
    intro s t X hs ht hX
    let x : Ends (Children r V) → Bool
      | .inl false => s = 1
      | .inl true => t = 1
      | .inr (i,_) => X i = 1
    have hv := h x
    rw [block_flux] at hv
    have hs' : (if s = 1 then (1:ℤ) else 0) = s := by
      rcases hs with rfl | rfl <;> simp
    have ht' : (if t = 1 then (1:ℤ) else 0) = t := by
      rcases ht with rfl | rfl <;> simp
    have hX' : (fun i => if X i = 1 then (1:ℤ) else 0) = X := by
      funext i
      rcases hX i with h | h <;> simp [h]
    simpa [x,A,B,flux,hs',ht',hX'] using hv
  refine ⟨htop,?_⟩
  intro i y
  let x : Ends (Children r V) → Bool
    | .inl _ => false
    | .inr (j,v) => if i = j then y v else false
  have hv := h x
  rw [block_flux,pathFlux_eq,pathFlux_eq] at hv
  have hstep := htop i.castSucc
  have hstep' := htop i.succ
  dsimp [A,B] at hstep hstep'
  simp [x,A,B,flux] at hv
  simp_rw [ite_and] at hv
  simp at hv
  have hchild :
      (∑ j, ∑ e, (z (.inr (j,e)) : ℤ) *
        ((if i = j then if y (g e).1 = true then 1 else 0 else 0) -
          if i = j then if y (g e).2 = true then 1 else 0 else 0)) =
        flux g (fun e => z (.inr (i,e))) y := by
    unfold flux
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [hchild] at hv
  cases hs : y (.inl false) <;> cases ht : y (.inl true) <;>
    simp [hs,ht] at hv ⊢ <;> linarith

/-- Zero flux around the ring fixes one difference and all child flows. -/
theorem ring_flow_converse [Fintype E] [NeZero r]
    (g : E → Ends V × Ends V) (z : TopBundle r E → ℕ)
    (h : ∀ x, flux (ring g) z x = 0) :
    ∃ D : ℤ,
      (∀ j, (z (.inl (false,j)) : ℤ)-z (.inl (true,j)) = D) ∧
      ∀ i, Flow g (fun e => z (.inr (i,e)))
        ((z (.inl (false,i-1)) : ℤ)-z (.inl (false,i))) := by
  let A : Fin r → ℕ := fun j => z (.inl (false,j))
  let B : Fin r → ℕ := fun j => z (.inl (true,j))
  obtain ⟨D,htop⟩ : ∃ D, ∀ j, (A j : ℤ)-B j = D := by
    apply circle_same_converse A B
    intro X hX
    let x : Children r V → Bool := fun i => X i.1 = 1
    have hv := h x
    rw [ring_flux] at hv
    have hX' : (fun i => if X i = 1 then (1:ℤ) else 0) = X := by
      funext i
      rcases hX i with h | h <;> simp [h]
    have hXi (i) : (if X i = 1 then (1:ℤ) else 0) = X i := congrFun hX' i
    simpa [x,A,B,flux,hXi] using hv
  refine ⟨D,htop,?_⟩
  intro i y
  let x : Children r V → Bool := fun j => if i = j.1 then y j.2 else false
  have hv := h x
  rw [ring_flux,circleFlux_eq,circleFlux_eq] at hv
  have hstep := htop (i-1)
  have hstep' := htop i
  dsimp [A,B] at hstep hstep'
  simp [x,A,B,flux] at hv
  simp_rw [ite_and] at hv
  simp at hv
  have hchild :
      (∑ j, ∑ e, (z (.inr (j,e)) : ℤ) *
        ((if i = j then if y (g e).1 = true then 1 else 0 else 0) -
          if i = j then if y (g e).2 = true then 1 else 0 else 0)) =
        flux g (fun e => z (.inr (i,e))) y := by
    unfold flux
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [hchild] at hv
  cases hs : y (.inl false) <;> cases ht : y (.inl true) <;>
    simp [hs,ht] at hv ⊢ <;> linarith

#print axioms rows_flow_converse
#print axioms block_flow_converse
#print axioms ring_flow_converse

end DirectedGap
