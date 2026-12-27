import LinkPaths.Mixed
import LinkPaths.Balance
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two disjoint mixed pairs

Start with two marks per color. With only one mixed pair,
change its first edge and then apply the same argument in reverse.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {A B M : Finset E} {a b u v x y : E} {p : E → Fin 3}


omit [Fintype E] [DecidableEq E] in
private theorem counts (p : E → Fin 3) (A : Finset E) :
    (A.filter fun e => p e = 0).card + (A.filter fun e => p e = 1).card +
      (A.filter fun e => p e = 2).card = A.card := by
  simpa only [Fin.sum_univ_three] using
    (card_eq_sum_card_fiberwise (s := A) (t := univ) (f := p) (fun _ _ => mem_univ _)).symm

omit [Fintype E] in
private theorem choices (A : Finset E) (p : E → Fin 3) {a : E} {i j k : Fin 3}
    (hh : (A.filter fun e => p e = i) = {a})
    (hz : (A.filter fun e => p e = k).card = 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ e ∈ A.erase a, p e = j := by
  intro e he
  obtain ⟨hne,h⟩ := mem_erase.mp he
  have h₁ : p e ≠ i := fun t => hne (mem_singleton.mp (hh ▸ mem_filter.mpr ⟨h,t⟩))
  have h₂ : p e ≠ k := by
    intro t
    have : e ∈ A.filter fun e => p e = k := mem_filter.mpr ⟨h,t⟩
    simp [card_eq_zero.mp hz] at this
  omega

private theorem disjoint_mixed
    (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (ha : A.card = 3) (hb : B.card = 3) (hd : Disjoint A B)
    (hf : ∀ i, ((A ∪ B).filter fun e => p e = i).card = 2) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ x ∈ A.erase a, ∃ y ∈ B.erase b,
      OnlyPair g (A ∪ B) a b ∧ OnlyPair g (A ∪ B) x y := by
  let c i := (A.filter fun e => p e = i).card
  have eq (i) : c i + (B.filter fun e => p e = i).card = 2 := by
    rw [← hf i,filter_union,card_union_of_disjoint (hd.mono
      (filter_subset _ _) (filter_subset _ _))]
  have pair (i) (h : c i = 1) :
      ∃ a ∈ A, ∃ b ∈ B, p a = i ∧ p b = i ∧ OnlyPair g (A ∪ B) a b ∧
        (A.filter fun e => p e = i) = {a} ∧ (B.filter fun e => p e = i) = {b} := by
    have h' : (B.filter fun e => p e = i).card = 1 := by have := eq i; omega
    obtain ⟨a,ha⟩ := card_eq_one.mp (show (A.filter fun e => p e = i).card = 1 from h)
    obtain ⟨b,hb⟩ := card_eq_one.mp h'
    obtain ⟨ha',pa⟩ := mem_filter.mp (ha.symm ▸ mem_singleton_self a)
    obtain ⟨hb',pb⟩ := mem_filter.mp (hb.symm ▸ mem_singleton_self b)
    refine ⟨a,ha',b,hb',pa,pb,⟨p,hp,pa.trans pb.symm,?_⟩,ha,hb⟩
    intro e he he'
    have hm : e ∈ (A ∪ B).filter fun e => p e = i := mem_filter.mpr ⟨he,he'.trans pa⟩
    simpa only [filter_union,ha,hb,mem_union,mem_singleton] using hm
  have h : c 0 + c 1 + c 2 = 3 := (counts p A).trans ha
  have t₀ := eq 0
  have t₁ := eq 1
  have t₂ := eq 2
  by_cases hm : c 0 = 1 ∧ c 1 = 1
  · obtain ⟨a,ha,b,hb,pa,pb,H,_⟩ := pair 0 hm.1
    obtain ⟨x,hx,y,hy,px,py,H',_⟩ := pair 1 hm.2
    have hxa : x ≠ a := by intro he; rw [he,pa] at px; contradiction
    have hyb : y ≠ b := by intro he; rw [he,pb] at py; contradiction
    exact ⟨a,ha,b,hb,x,mem_erase.mpr ⟨hxa,hx⟩,y,mem_erase.mpr ⟨hyb,hy⟩,H,H'⟩
  have all (k : ℕ) (hk : k ≤ 2) : ∃ i, c i = k := by
    by_contra! hn
    have := hn 0
    have h' := hn 1
    have h'' := hn 2
    omega
  obtain ⟨i,hi⟩ := all 1 (by decide)
  obtain ⟨j,hj⟩ := all 2 le_rfl
  obtain ⟨k,hk⟩ := all 0 (by decide)
  have hij : i ≠ j := by rintro rfl; omega
  have hik : i ≠ k := by rintro rfl; omega
  have hjk : j ≠ k := by rintro rfl; omega
  obtain ⟨a,ha',b,hb',pa,pb,H,h₁,h₂⟩ := pair i hi
  have hA := choices A p h₁ hk hij hik hjk
  have hB := choices B p h₂ (hjk := hjk.symm) (hij := hik) (hik := hij)
    (by have := eq j; omega)
  have ca : (A.erase a).card = 2 := by rw [card_erase_of_mem ha',ha]
  have cb : (B.erase b).card = 2 := by rw [card_erase_of_mem hb',hb]
  obtain ⟨x,hx,y,hy,hxy⟩ := change_mixed hp (pa.trans pb.symm)
    (hij.symm.trans_eq pa.symm) (hik.symm.trans_eq pa.symm) hjk ca cb hA hB hb'
  by_cases hy' : y = b
  · subst y
    obtain ⟨v,hv,u,hu,hvu⟩ := change_mixed hp (pb.trans pa.symm)
      (hik.symm.trans_eq pb.symm) (hij.symm.trans_eq pb.symm) hjk.symm cb ca hB hA ha'
    rw [union_comm] at hvu
    by_cases hu' : u = a
    · subst u
      exact ⟨x,(mem_erase.mp hx).2,b,hb',a,mem_erase.mpr ⟨(mem_erase.mp hx).1.symm,ha'⟩,
        v,hv,hxy,hvu.flip⟩
    exact ⟨a,ha',b,hb',u,mem_erase.mpr ⟨hu',hu⟩,v,hv,H,hvu.flip⟩
  exact ⟨a,ha',b,hb',x,hx,y,mem_erase.mpr ⟨hy',hy⟩,H,hxy⟩

/-- Two disjoint mixed pairs can each occupy one color on their own.
The two partitions need not agree. -/
theorem two_mixed (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (ha : A.card = 3) (hb : B.card = 3) (hd : Disjoint A B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ x ∈ A.erase a, ∃ y ∈ B.erase b,
      OnlyPair g (A ∪ B) a b ∧ OnlyPair g (A ∪ B) x y := by
  obtain ⟨q,hq,hf⟩ := equitable (A ∪ B) hp
  apply disjoint_mixed hq ha hb hd
  have h := counts q (A ∪ B)
  rw [card_union_of_disjoint hd,ha,hb] at h
  have h₁ := hf 0 1
  have h₂ := hf 1 0
  have h₃ := hf 0 2
  have h₄ := hf 2 0
  have h₅ := hf 1 2
  have h₆ := hf 2 1
  intro i
  have t : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases t with rfl|rfl|rfl <;> omega

#print axioms two_mixed

end
end RailBridge.Precolor
