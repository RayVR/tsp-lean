import PetersenMarked
import JoinFrame
import FrameCover

/-!
# A triangle-free graph with a Petersen interface

Subdivide three disjoint edges of the complete bipartite graph on two sets of four vertices.
Use one such block at each Petersen vertex. Identify the two subdivision points on each Petersen edge.
Each shared vertex has two incident edges in each of two blocks.
-/
namespace Petersen.Blocks

open Finset RailBridge RailBridge.Paired
noncomputable section

abbrev Point := Fin 3 ⊕ Fin 8
abbrev Link := (Fin 3 × Bool) ⊕ Fin 13
abbrev Site := Edge ⊕ (City × Fin 8)
abbrev Wire := City × Link

/-- The first three diagonal edges each have two segments. -/
def piece : Link → Point × Point
  | .inl (j,b) => (.inl j, .inr (if b then ⟨j.val + 4, by omega⟩ else ⟨j.val, by omega⟩))
  | .inr e => ![(.inr 0, .inr 5), (.inr 0, .inr 6), (.inr 0, .inr 7),
      (.inr 1, .inr 4), (.inr 1, .inr 6), (.inr 1, .inr 7),
      (.inr 2, .inr 4), (.inr 2, .inr 5), (.inr 2, .inr 7),
      (.inr 3, .inr 4), (.inr 3, .inr 5), (.inr 3, .inr 6), (.inr 3, .inr 7)] e

/-- The six terminal links are the three ports of the piece. -/
theorem piece_ports : RailBridge.Branch.Piece piece (fun j b => .inl (j,b)) := by
  constructor
  · intro j
    ext l
    rcases l with ⟨k,b⟩|e
    · by_cases h : k = j
      · subst k
        cases b <;> simp [RailBridge.Paired.star,piece]
      · simp [RailBridge.Paired.star,piece,h]
    · fin_cases e <;> simp [RailBridge.Paired.star,piece]
  · intro j b c h
    exact congrArg Prod.snd (Sum.inl.inj h)
  · rintro (⟨j,b⟩|e)
    · exact ⟨if b then ⟨j.val + 4,by omega⟩ else ⟨j.val,by omega⟩,rfl⟩
    · fin_cases e <;> simp [piece]

/-- Each internal vertex has degree four in the piece. -/
theorem piece_degree : ∀ i, (star piece (.inr i)).card = 4 := by decide +kernel

def attach (v : City) : Point → Site := RailBridge.Branch.place incidence v

def graph (e : Wire) : Site × Site :=
  (attach e.1 (piece e.2).1, attach e.1 (piece e.2).2)

def arm (p : Port) (b : Bool) : Wire :=
  let q := incidence.symm p
  (q.1,.inl (q.2,b))

theorem rotate : ∀ v j, rotor (incidence (v,j)) = incidence (v,j+1) := by decide +kernel

theorem attach_inj (v : City) : Function.Injective (attach v) := by
  have hi : ∀ v j k, (incidence (v,j)).1 = (incidence (v,k)).1 → j = k := by decide +kernel
  rintro (j|i) (k|l) h
  · exact congrArg Sum.inl (hi v j k (by simpa [attach,RailBridge.Branch.place] using h))
  · simp [attach,RailBridge.Branch.place] at h
  · simp [attach,RailBridge.Branch.place] at h
  · simpa [attach,RailBridge.Branch.place] using h

theorem anchor (e : Wire) : ∃ i, (graph e).2 = .inr (e.1,i) := by
  have h : ∀ l, ∃ i, (piece l).2 = .inr i := by decide +kernel
  obtain ⟨i,hi⟩ := h e.2
  exact ⟨i,by simp [graph,hi,attach,RailBridge.Branch.place]⟩

private theorem same_block (e : Wire) (v : City) (i : Fin 8)
    (h : (graph e).1 = .inr (v,i) ∨ (graph e).2 = .inr (v,i)) : e.1 = v := by
  have aux (a : Point) (ha : attach e.1 a = .inr (v,i)) : e.1 = v := by
    cases a <;> simp [attach,RailBridge.Branch.place] at ha
    exact ha.1
  exact h.elim (aux _) (aux _)

theorem inner_star (v : City) (i : Fin 8) :
    star graph (.inr (v,i)) = (star piece (.inr i)).image (v,·) := by
  ext ⟨w,e⟩
  by_cases h : w = v
  · subst w
    have hi (a : Point) : attach v a = .inr (v,i) ↔ a = .inr i :=
      by change attach v a = attach v (.inr i) ↔ _; exact (attach_inj v).eq_iff
    simp [Paired.star,graph,hi]
  have hf : (graph (w,e)).1 ≠ .inr (v,i) := fun a => h (same_block _ _ _ (.inl a))
  have hs : (graph (w,e)).2 ≠ .inr (v,i) := fun a => h (same_block _ _ _ (.inr a))
  simp [Paired.star,hf,hs,Ne.symm h]

theorem arm_inj : Function.Injective (Function.uncurry arm) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ h
  simp only [Function.uncurry,arm,Prod.mk.injEq,Sum.inl.injEq] at h
  exact Prod.ext (incidence.symm.injective (Prod.ext h.1 h.2.1)) h.2.2

theorem outer_star (e : Edge) :
    star graph (.inl e) = univ.image (fun t : Bool × Bool => arm (e,t.1) t.2) := by
  ext ⟨v,l⟩
  obtain ⟨i,hi⟩ := anchor (v,l)
  simp only [Paired.star,mem_filter,mem_univ,true_and,hi,reduceCtorEq,decide_false,
    ne_eq,Bool.not_eq_false,decide_eq_true_eq,mem_image]
  rcases l with ⟨j,b⟩|d
  · simp only [graph,piece,attach,RailBridge.Branch.place,Sum.elim_inl,Sum.inl.injEq]
    constructor
    · intro h
      refine ⟨((incidence (v,j)).2,b),?_⟩
      rw [← h]
      simp [arm]
    rintro ⟨⟨a,c⟩,h⟩
    simp only [arm,Prod.mk.injEq,Sum.inl.injEq] at h
    have ht : incidence.symm (e,a) = (v,j) := Prod.ext h.1 h.2.1
    exact congrArg Prod.fst (incidence.symm_apply_eq.mp ht).symm
  · have ha : ∀ d, ∃ i, (piece (.inr d)).1 = .inr i := by decide +kernel
    obtain ⟨j,hj⟩ := ha d
    simp [graph,hj,attach,RailBridge.Branch.place,arm]

theorem outer_sum (f : Wire → ℕ) (e : Edge) :
    ∑ a ∈ star graph (.inl e), f a =
      (f (arm (e,false) false) + f (arm (e,false) true)) +
      (f (arm (e,true) false) + f (arm (e,true) true)) := by
  have hi : Function.Injective (fun t : Bool × Bool => arm (e,t.1) t.2) := by
    intro a b h
    have ht : ((e,a.1),a.2) = ((e,b.1),b.2) := arm_inj h
    exact Prod.ext (congrArg (fun t => t.1.2) ht) (congrArg (fun t : Port × Bool => t.2) ht)
  rw [outer_star,sum_image hi.injOn,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_bool,Fintype.sum_bool]
  ac_rfl

theorem degree (a : Site) : (star graph a).card = 4 := by
  rcases a with e|⟨v,i⟩
  · simpa using outer_sum (fun _ => 1) e
  rw [inner_star,card_image_of_injective _ (Prod.mk_right_injective v)]
  exact piece_degree i

theorem loopless (e : Wire) : (graph e).1 ≠ (graph e).2 :=
  fun h => (show ∀ l, (piece l).1 ≠ (piece l).2 by decide +kernel) _ (attach_inj _ h)

theorem simple (e f : Wire)
    (h : graph e = graph f ∨ graph e = (graph f).swap) : e = f := by
  obtain ⟨i,hi⟩ := anchor e
  have hv : f.1 = e.1 := by
    apply same_block f e.1 i
    rcases h with h|h <;> rw [h] at hi
    · exact .inr hi
    · exact .inl hi
  have hl : ∀ a b, piece a = piece b ∨ piece a = (piece b).swap → a = b := by decide +kernel
  refine Prod.ext hv.symm (hl _ _ ?_)
  simp only [graph,hv,Prod.swap_prod_mk,Prod.mk.injEq,(attach_inj e.1).eq_iff] at h
  exact h.imp (fun t => Prod.ext t.1 t.2) (fun t => Prod.ext t.1 t.2)

/-- The Boolean argument selects the orientation of each edge. -/
def endpoint {α : Type} (p : α × α) (b : Bool) : α := if b then p.2 else p.1

private theorem block_alt (e f d : Wire) (b c k : Bool)
    (h : endpoint (graph e) b = endpoint (graph f) (!c))
    (h' : endpoint (graph d) k = endpoint (graph e) (!b)) : e.1 = f.1 ∨ e.1 = d.1 := by
  obtain ⟨i,hi⟩ := anchor e
  cases b
  · right
    symm
    apply same_block d e.1 i
    cases k
    · exact .inl (h'.trans hi)
    · exact .inr (h'.trans hi)
  · left
    symm
    apply same_block f e.1 i
    cases c
    · exact .inr (h.symm.trans hi)
    · exact .inl (h.symm.trans hi)

private theorem in_piece (e f : Wire) (b c : Bool) (hv : e.1 = f.1)
    (h : endpoint (graph e) b = endpoint (graph f) c) :
    endpoint (piece e.2) b = endpoint (piece f.2) c := by
  apply attach_inj f.1
  cases b <;> cases c <;> simpa only [graph,hv,endpoint,↓reduceIte,Bool.false_eq_true] using h

set_option maxHeartbeats 3000000 in
theorem triangle_free (e f d : Wire) (b c k : Bool)
    (h : endpoint (graph e) b = endpoint (graph f) (!c))
    (h' : endpoint (graph f) c = endpoint (graph d) (!k)) :
    endpoint (graph d) k ≠ endpoint (graph e) (!b) := by
  intro h''
  have h₁ := block_alt e f d b c k h h''
  have h₂ := block_alt f d e c k b h' h
  have h₃ := block_alt d e f k b c h'' h'
  have he : e.1 = f.1 ∧ f.1 = d.1 := by
    rcases h₁ with a|a
    · refine ⟨a,?_⟩
      exact h₃.elim (fun t => a.symm.trans t.symm) Eq.symm
    rcases h₂ with b|b
    · exact ⟨a.trans b.symm,b⟩
    · exact ⟨b.symm,b.trans a⟩
  have hl : ∀ (a b c : Link) (x y z : Bool),
      endpoint (piece a) x = endpoint (piece b) (!y) →
      endpoint (piece b) y = endpoint (piece c) (!z) →
      endpoint (piece c) z ≠ endpoint (piece a) (!x) := by decide +kernel
  exact hl _ _ _ b c k (in_piece e f _ _ he.1 h) (in_piece f d _ _ he.2 h')
    (in_piece d e _ _ (he.1.trans he.2).symm h'')

#print axioms simple
#print axioms triangle_free
#print axioms degree

end
end Petersen.Blocks
