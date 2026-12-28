import SquareSwitch.Law
import Prescribed.Separators
import CycleMidpoint.Minority

/-!
# Parity of the interior of a closed shore

Every mixed row is the union of two matchings. In a simple graph
an unused edge inside a closed shore forces the entire square inside.
Thus the other row has an even number of edges in the shore.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable (s : Switches g I) {U : Finset V} {A : Finset I} {e : E} {i : I}

theorem matching (A : Finset I) (v : V) :
    ((s.row A ∩ color s.first true) ∩ star g v).card = 1 := by
  obtain ⟨a,j,ha,hs,hj,hi,hb⟩ := s.atStar v
  have h : (s.row A ∩ color s.first true) ∩ star g v =
      (star g v).filter fun e => s.mixed A e = true ∧ s.first e = true := by
    ext
    simp [row,color,and_comm,and_left_comm,and_assoc]
  rw [h,card_filter,← hs,sum_image ha.injOn]
  simp only [mixed,hb,hi,first,hj,Fintype.sum_prod_type,Fintype.sum_bool]
  generalize decide (j false ∈ A) = d
  generalize decide (j true ∈ A) = c
  cases d <;> cases c <;> decide

theorem even_size (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hf : ∀ e ∈ s.row A, (g e).1 ∈ U ↔ (g e).2 ∈ U) :
    Even U.card := by
  let M := s.row A ∩ color s.first true
  have he : M ∩ border g U = ∅ := eq_empty_iff_forall_not_mem.mpr fun z hz =>
    (mem_border.mp (mem_inter.mp hz).2) (hf _ (mem_inter.mp (mem_inter.mp hz).1).1)
  have hw := CycleMidpoint.shore_degrees hl M U
  rw [he,card_empty,zero_add] at hw
  simp only [M,s.matching,sum_const,smul_eq_mul,mul_one] at hw
  exact even_iff_two_dvd.mpr ⟨_,hw⟩

private theorem selected_inside (hq : s.Square i) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ u v, u ≠ v → (star g u ∩ star g v).card ≤ 1)
    (hf : ∀ e ∈ s.row A, (g e).1 ∈ U ↔ (g e).2 ∈ U)
    (ht : e ∈ s.tile i) (he : e ∈ inside g U) (hn : e ∉ s.row A) :
    s.active A i ⊆ inside g U := by
  have hi := (mem_filter.mp ht).2
  obtain ⟨x,hx,hx'⟩ := s.next_at (star_left hl e) A
  obtain ⟨y,hy,hy'⟩ := s.next_at (star_right hl e) A
  rw [hi] at hx hy
  have hxy : x ≠ y := by
    intro h
    have h₁ : e ∈ star g (g e).1 ∩ star g (g e).2 := mem_inter.mpr ⟨star_left hl e,star_right hl e⟩
    have h₂ : x ∈ star g (g e).1 ∩ star g (g e).2 := mem_inter.mpr ⟨hx',h.symm ▸ hy'⟩
    have heq := card_le_one.mp (hs _ _ (hl e)) e h₁ x h₂
    exact hn (heq.symm ▸ (mem_inter.mp hx).2)
  have ha : s.active A i = {x,y} :=
    (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by rw [s.active_two _ _ hq,card_pair hxy])).symm
  have hp {v z} (hz : z ∈ s.active A i) (hv : v ∈ U) (ha : z ∈ star g v) :
      z ∈ inside g U := by
    have h := hf _ (mem_inter.mp hz).2
    rw [mem_inside]
    rcases (CycleMidpoint.star_iff hl).mp ha with h'|h'
    · exact ⟨h'.symm ▸ hv,h.mp (h'.symm ▸ hv)⟩
    exact ⟨h.mpr (h'.symm ▸ hv),h'.symm ▸ hv⟩
  rw [ha]
  exact insert_subset (hp hx (mem_inside.mp he).1 hx')
    (singleton_subset_iff.mpr (hp hy (mem_inside.mp he).2 hy'))

private theorem whole (hq : s.Square i) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ u v, u ≠ v → (star g u ∩ star g v).card ≤ 1)
    (hf : ∀ e ∈ s.row A, (g e).1 ∈ U ↔ (g e).2 ∈ U)
    (ht : e ∈ s.tile i) (he : e ∈ inside g U) (hn : e ∉ s.row A) :
    s.tile i ⊆ inside g U := by
  have hx := s.selected_inside hq hl hs hf ht he hn
  intro z hz
  have hh {v} (hv : z ∈ star g v) : v ∈ U := by
    obtain ⟨w,hw,hw'⟩ := s.next_at hv A
    rw [(mem_filter.mp hz).2] at hw
    have h := mem_inside.mp (hx hw)
    rcases (CycleMidpoint.star_iff hl).mp hw' with h₁|h₁
    · exact h₁ ▸ h.1
    exact h₁ ▸ h.2
  exact mem_inside.mpr ⟨hh (star_left hl z),hh (star_right hl z)⟩

variable [Fintype I]

theorem even_inside (hq : ∀ i, s.Square i) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ u v, u ≠ v → (star g u ∩ star g v).card ≤ 1)
    (hf : ∀ e ∈ s.row A, (g e).1 ∈ U ↔ (g e).2 ∈ U) :
    Even (color (s.mixed A) false ∩ inside g U).card := by
  let M := color (s.mixed A) false
  rw [← s.total_fee (M ∩ inside g U)]
  refine even_sum _ fun i _ => ?_
  unfold fee
  by_cases h : ((M ∩ inside g U) ∩ s.tile i).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    obtain ⟨hm,hi⟩ := mem_inter.mp h₁
    have hx := s.whole (hq i) hl hs hf h₂ hi (by simpa [M,color,row] using hm)
    rw [inter_assoc,inter_eq_right.mpr hx,inter_comm]
    unfold M
    rw [s.other]
    change Even (s.active (A ∆ univ) i).card
    rw [s.active_two _ _ (hq i)]
    decide
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Even.zero

end Switches

end
end RailBridge.SquareSwitch
