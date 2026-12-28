import RemovableCycles.Basic
import ForkGraph
import QuarticOrientation

/-!
# The obstruction to a specified split

A cut of size four can block at most one partner of a fixed edge at a vertex.
Every other pairing preserves the minimum cut. The argument permits parallel edges.
-/

namespace RailBridge.RemovableCycles
open Finset Uniform Paired CycleMidpoint
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {v : V} {m : Finset E → ℝ} {A : Finset E} {e f : E}

variable {p : Fin 4 → E} {a : Fin 4 → Rest v}

/-- A shore with four boundary edges receives precisely the two specified edges from `v`. -/
def Blocked (g : E → V × V) (v : V) (e f : E) : Prop :=
  ∃ S : Finset V, v ∉ S ∧ (border g S).card = 4 ∧ star g v ∩ border g S = {e,f}

theorem Blocked.unique (hg : Quartic g) {d : E} (hef : e ≠ f) (hed : e ≠ d)
    (hf : Blocked g v e f) (hd : Blocked g v e d) : f = d := by
  obtain ⟨S,hs,hS,h1⟩ := hf
  obtain ⟨T,ht,hT,h2⟩ := hd
  have h := tight_pairs hg hs ht hS hT (by rw [h1,card_pair hef]) (by rw [h2,card_pair hed])
  rw [h1,h2] at h
  rcases h with h|h
  · exact (mem_insert.mp (show f ∈ ({e,d} : Finset E) by rw [h]; simp)).resolve_left
      hef.symm |> mem_singleton.mp
  · have hh := mem_sdiff.mp (show e ∈ star g v \ {e,f} by rw [← h]; simp)
    exact (hh.2 (mem_insert_self _ _)).elim

variable [Fintype V]

private theorem split_cut (h : Incidences g v p a)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hg : Quartic g)
    (hh : ¬ Blocked g v (p 0) (p 1)) (f : Rest v → Bool) (hn : PathSubtour.Nonconstant f) :
    4 ≤ boundary (smooth g a) f := by
  by_contra! hlt
  obtain ⟨i,j,hij⟩ := hn
  have hmin (b : Bool) : 4 ≤ boundary g (putAt f b) :=
    hg.cuts _ ⟨i.val,j.val,by simpa only [putAt_val] using hij⟩
  obtain ⟨b,hb⟩ := Incidences.pair_cost (f (a 0)) (f (a 1)) (f (a 2)) (f (a 3))
  have hc := h.cut hl f b
  rw [Fin.sum_univ_four] at hc
  rcases hb with hle | ⟨_,h01,h23,h02⟩
  · have := hmin b
    omega
  let F := putAt f (f (a 2))
  let S := univ.filter fun u => F u ≠ f (a 2)
  have hv : v ∉ S := by simp [S,F,putAt]
  have hu (j : Fin 4) : (a j).val ∈ S ↔ f (a j) ≠ f (a 2) := by
    simp [S,F,putAt_val]
  have hs : (border g S).card = boundary g F := by
    rw [card_border_boundary]
    refine sum_congr rfl fun e _ => ?_
    have key : ∀ x y z : Bool, jump (decide (x ≠ z)) (decide (y ≠ z)) = jump x y := by decide
    simpa only [S,mem_filter,mem_univ,true_and] using key (F (g e).1) (F (g e).2) (f (a 2))
  have hF : boundary g F = 4 := by
    have hd := h.cut hl f (f (a 2))
    rw [Fin.sum_univ_four] at hd
    simp only [← h01,← h23,jump,if_true,if_neg h02.symm] at hd
    have he := Nat.even_iff.mp (cut_even hg S)
    rw [← card_border_boundary,hs] at he
    have := hmin (f (a 2))
    unfold F at *
    omega
  apply hh
  refine ⟨S,hv,hs.trans hF,?_⟩
  have hent (i) : p i ∈ border g S ↔ f (a i) ≠ f (a 2) := by
    rcases h.ends i with hi|hi <;> simp [mem_border,hi,hv,hu]
  have mem (i) : p i ∈ star g v := h.image ▸ mem_image_of_mem p (mem_univ i)
  ext e
  constructor
  · intro he
    obtain ⟨he,hb⟩ := mem_inter.mp he
    rw [← h.image] at he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    rw [hent] at hb
    fin_cases i
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exact (hb rfl).elim
    · exact (hb h23.symm).elim
  · intro he
    rcases mem_insert.mp he with rfl|he
    · exact mem_inter.mpr ⟨mem 0,(hent 0).mpr h02⟩
    rw [mem_singleton] at he
    exact he.symm ▸ mem_inter.mpr ⟨mem 1,(hent 1).mpr (h01 ▸ h02)⟩

private theorem degree_test (h : Incidences g v p a)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hg : Quartic g)
    (hh : ¬ Blocked g v (p 0) (p 1)) [Nontrivial (Rest v)] (w : Rest v) :
    (star (smooth g a) w).card = 4 ∧ ¬ (a 0 = w ∧ a 1 = w) ∧ ¬ (a 2 = w ∧ a 3 = w) := by
  let f := fun u : Rest v => decide (u = w)
  have hput : putAt f false = fun u => decide (u = w.val) := by
    funext u
    by_cases hu : u = v
    · simp [putAt,hu,Ne.symm w.property]
    simp [putAt,hu,f,Subtype.ext_iff]
  have hstar {T D : Type} [DecidableEq T] [Fintype D] (G : D → T × T) (z : T) :
      boundary G (fun u => decide (u = z)) = (star G z).card := by
    simpa [star_border] using (card_border_boundary (g := G) {z}).symm
  obtain ⟨u,hu⟩ := exists_ne w
  have hmin := split_cut h hl hg hh f ⟨u,w,by simp [f,hu]⟩
  have hc := h.cut hl f false
  rw [hput,hstar,hg.degree,Fin.sum_univ_four] at hc
  have key : ∀ x y z t : Bool, jump x y + jump z t ≤
      jump false x + jump false y + jump false z + jump false t ∧
      (jump false x + jump false y + jump false z + jump false t ≤ jump x y + jump z t →
       ¬ (x = true ∧ y = true) ∧ ¬ (z = true ∧ t = true)) := by decide
  obtain ⟨hle,he⟩ := key (f (a 0)) (f (a 1)) (f (a 2)) (f (a 3))
  exact ⟨(hstar (smooth g a) w).symm.trans (show boundary (smooth g a) f = 4 by omega),
    by simpa only [f,decide_eq_true_eq] using he (by omega)⟩

theorem split_valid (h : Incidences g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hg : Quartic g) (hh : ¬ Blocked g v (p 0) (p 1)) [Nontrivial (Rest v)] :
    Quartic (smooth g a) ∧ ∀ d, (smooth g a d).1 ≠ (smooth g a d).2 := by
  have hd := degree_test h hl hg hh
  refine ⟨⟨fun w => (hd w).1,split_cut h hl hg hh⟩,?_⟩
  rintro (b|d)
  · cases b
    · exact fun h => (hd (a 1)).2.1 ⟨h,rfl⟩
    · exact fun h => (hd (a 3)).2.2 ⟨h,rfl⟩
  · exact fun h => hl d.val (congrArg Subtype.val h)

end
end RailBridge.RemovableCycles
