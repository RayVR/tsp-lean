import PathExchanges

/-!
# Two end exchanges share enough rows

Both end steps are present in each selected row. This condition also
works for paths of length two. The count for the union uses the bound
on duplicates in exposed rows.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset

variable {I : Type} {R : Equiv.Perm (I × Bool)} {n k : ℕ}

section

variable (d : CapRow R) (i : I)

/-- An end exchange can use the direct cap edge and both end steps. -/
private def clean (s : Bool) : Prop :=
  d.u i = 1 ∧ d.x (i,s) = 1 ∧ d.y (i,false) = 0 ∧ d.y (i,true) = 0

private instance (s : Bool) : Decidable (d.clean i s) := by unfold clean; infer_instance

private theorem clean_permits {s : Bool} (h : d.clean i s) :
    d.permits n i (if s then n+1 else 0) := by
  obtain ⟨hu,hx,hl,hr⟩ := h
  cases s <;> simp [permits,straight,hu,hx,hl,hr,show 1 ≠ n+3 by omega,
    show 2 ≠ n+3 by omega]

/-- If the two ports have even incidence, one of them has two single uses. -/
private theorem touches (hR : ∀ p, p.1 ≠ (R p).1) (hc : d.connected) (hu : d.u i = 0) :
    d.x (i,false) + d.y (i,false) = 1 ∨ d.x (i,true) + d.y (i,true) = 1 := by
  classical
  by_contra! hn
  have htail (p : I × Bool) (h : d.x p + d.y p = 1) : p.1 ≠ i := by
    obtain ⟨v,b⟩ := p
    rintro (rfl : v = i)
    cases b
    · exact hn.1 h
    · exact hn.2 h
  have hhead (p : I × Bool) (h : d.x p + d.y p = 1) : (R p).1 ≠ i := by
    intro he
    have hb := d.balance (R p)
    rw [R.symm_apply_apply,h,he,hu] at hb
    have := d.short (R p)
    exact htail (R p) (by omega) he
  have h := hc (fun v => decide (v = i))
    (fun p hp => by simp [htail p hp,hhead p hp]) i (R (i,false)).1
  have hne : i ≠ (R (i,false)).1 := hR (i,false)
  simp [hne.symm] at h

private theorem one_end (hR : ∀ p, p.1 ≠ (R p).1) (hc : d.connected) (s : Bool) :
    d.x (i,s) + (if d.merges i then 1 else 0) + 1 ≤
      d.y (i,false) + d.y (i,true) + d.u i + if d.clean i s then 1 else 0 := by
  have ht := d.touches i hR hc
  have hl := d.balance (i,false)
  have hr := d.balance (i,true)
  dsimp only at hl hr
  have := d.unit i
  have := d.direct (i,false)
  have := d.direct (i,true)
  have := d.short (i,false)
  have := d.short (i,true)
  unfold merges clean
  cases s <;> split_ifs <;> omega

private theorem both_ends :
    d.x (i,false) + d.x (i,true) + 2 * (if d.merges i then 1 else 0) +
      (if d.exposed i false then 1 else 0) + (if d.exposed i true then 1 else 0) ≤
    d.y (i,false) + d.y (i,true) +
      2 * (if d.clean i false ∨ d.clean i true then 1 else 0) +
      2 * (if d.exposed i false ∧ d.x (i,false) + d.y (i,false) = 2 then 1 else 0) +
      2 * (if d.exposed i true ∧ d.x (i,true) + d.y (i,true) = 2 then 1 else 0) := by
  have hl := d.balance (i,false)
  have hr := d.balance (i,true)
  dsimp only at hl hr
  have := d.unit i
  have := d.direct (i,false)
  have := d.direct (i,true)
  have := d.short (i,false)
  have := d.short (i,true)
  unfold merges exposed clean
  simp only [Bool.not_true,Bool.not_false]
  split_ifs <;> omega

end

/-- The lower end has room for all possible mergers and the surplus.
Both ends together have room for disjoint choices. -/
theorem end_counts (d : Fin (3*k) → CapRow R) (i : I) (hR : ∀ p, p.1 ≠ (R p).1)
    (hjoin : ∀ j, (d j).connected)
    {t : ℕ} (hu : ∑ j, (d j).u i = 2*k + 2*t)
    (hx : ∀ b, ∑ j, (d j).x (i,b) = k + t)
    (hy : ∀ b, (∑ j, (d j).y (i,b)) + t = k)
    (he : ∀ s, 2 * ((univ.filter fun j => (d j).exposed i s).filter
      fun j => (d j).x (i,s) + (d j).y (i,s) = 2).card ≤
        (univ.filter fun j => (d j).exposed i s).card)
    (E : ℕ → Finset (Fin (3*k))) (hE : ∀ a j, (d j).permits n i a → j ∈ E a) :
    t + (univ.filter fun j => (d j).merges i).card ≤ (E 0).card ∧
    t ≤ (E (n+1)).card ∧
    2*t + (univ.filter fun j => (d j).merges i).card ≤ (E 0 ∪ E (n+1)).card := by
  let C (s : Bool) := univ.filter fun j => (d j).clean i s
  have hc (s : Bool) : C s ⊆ E (if s then n+1 else 0) := fun j hj =>
    hE _ _ ((d j).clean_permits i (mem_filter.mp hj).2)
  have := hy false
  have := hy true
  have h (s : Bool) : t + (univ.filter fun j => (d j).merges i).card ≤
      (E (if s then n+1 else 0)).card := by
    refine le_trans ?_ (card_le_card (hc s))
    have hsum := sum_le_sum (s := univ) fun j _ => (d j).one_end i hR (hjoin j) s
    simp only [sum_add_distrib,← card_filter,hx,hu,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one] at hsum
    unfold C
    omega
  refine ⟨h false,(Nat.le_add_right _ _).trans (h true),?_⟩
  refine le_trans ?_ (card_le_card (union_subset_union (hc false) (hc true)))
  have hsum := sum_le_sum (s := univ) fun j _ => (d j).both_ends i
  simp only [sum_add_distrib,← mul_sum,← card_filter,hx,filter_or] at hsum
  simp only [filter_filter] at he
  have := he false
  have := he true
  unfold C
  omega

#print axioms end_counts

end RailBridge.Subdivision.Triangles.CapRow
