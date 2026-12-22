import BorsukUlam.Specs.BorsukUlam
import BorsukUlam.Impl.Combinatorics.KyFan
import BorsukUlam.Impl.Topology.DiscreteReduction

namespace Impl.BorsukUlam

open Specs.BorsukUlam

/-- **Borsuk–Ulam Theorem (`n = 0` base case)**:
for every function `f : S^0 → ℝ^0`, any basepoint `x ∈ S^0` satisfies `f x = f (-x)`
since `ℝ^0` has a unique point. -/
theorem borsuk_ulam_zero
    (f : UnitSphere 0 → EuclideanSpace ℝ (Fin 0)) :
    ∃ x : UnitSphere 0, f x = f (antipodal x) := by
  refine ⟨basePoint 0, ?_⟩
  ext i
  exact Fin.elim0 i

/-- **Borsuk–Ulam Theorem (`n ≥ 1` case)**:
if `f : S^n → ℝ^n` is continuous and `n > 0`, assuming no antipodal coincidence produces
a bounded odd labeling on a grid sphere `S_m^n` without complementary edges
(`Impl.Topology.DiscreteReduction.exists_bounded_odd_label_of_no_antipodal`), contradicting
Ky Fan's discrete Borsuk–Ulam lemma (`Impl.Combinatorics.KyFan.no_bounded_odd_label`). -/
theorem borsuk_ulam_pos (n : ℕ) (hn : 0 < n)
    (f : UnitSphere n → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) :
    ∃ x : UnitSphere n, f x = f (antipodal x) := by
  by_contra hno
  obtain ⟨m, lam, hm, hodd, hnc, hb⟩ :=
    Impl.Topology.DiscreteReduction.exists_bounded_odd_label_of_no_antipodal n hn f hf hno
  exact Impl.Combinatorics.KyFan.no_bounded_odd_label hm lam hodd hnc hb

/-- **Borsuk–Ulam Theorem** for every dimension `n : ℕ`:
every continuous map `f : S^n → ℝ^n` identifies at least one pair of antipodal points `x` and `-x`. -/
theorem borsuk_ulam (n : ℕ)
    (f : UnitSphere n → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) :
    ∃ x : UnitSphere n, f x = f (antipodal x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact borsuk_ulam_zero f
  · exact borsuk_ulam_pos n hn f hf

/-- Packaged form matching `Specs.BorsukUlam.BorsukUlamStatement`. -/
theorem borsukUlamStatement : BorsukUlamStatement :=
  borsuk_ulam

end Impl.BorsukUlam
