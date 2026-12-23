import Prescribed.Touch

namespace RailBridge.Paired
open Finset Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

structure GateCut (g : E → V × V) (r : V) (Q K P : Finset V) : Prop where
  size : K.card = 2
  near : Q.Nonempty
  far : P.Nonempty
  rn : r ∉ Q
  rk : r ∉ K
  rf : r ∉ P
  nq : Disjoint Q K
  fq : Disjoint P K
  nf : Disjoint Q P
  cover : ∀ v, v = r ∨ v ∈ Q ∨ v ∈ K ∨ v ∈ P
  gap : ∀ v ∈ Q, ∀ w ∈ P, ¬ Touch g v w

omit [Fintype V] in
theorem GateCut.flip {g : E → V × V} {r : V} {Q K P : Finset V}
    (h : GateCut g r Q K P) : GateCut g r P K Q := by
  refine ⟨h.size, h.far, h.near, h.rf, h.rk, h.rn, h.fq, h.nq, h.nf.symm,
    fun v => ?_, fun v hv w hw ht => h.gap w hw v hv ht.symm⟩
  rcases h.cover v with hvr | hvQ | hvK | hvP
  · exact Or.inl hvr
  · exact Or.inr (Or.inr (Or.inr hvQ))
  · exact Or.inr (Or.inr (Or.inl hvK))
  · exact Or.inr (Or.inl hvP)

end RailBridge.Paired
