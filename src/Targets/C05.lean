import BorsukUlam.Specs.BorsukUlam
import BorsukUlam.Specs.AlternatingLabel
import BorsukUlam.Impl.Topology.DiscreteReduction

/-- Continuous-to-discrete reduction for Borsuk–Ulam (`n ≥ 1`):
if a continuous map `f : S^n → ℝ^n` has no antipodal coincidence `f x = f (-x)`,
then for some grid resolution `m ≥ 1` there exists an odd labeling
`lam : S_m^n → {±1, ..., ±n}` with no complementary edges. -/
theorem verify_c05 (n : ℕ) (hn : 0 < n)
    (f : Specs.BorsukUlam.UnitSphere n → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f)
    (hno : ¬ ∃ x : Specs.BorsukUlam.UnitSphere n, f x = f (Specs.BorsukUlam.antipodal x)) :
    ∃ (m : ℕ) (lam : (Fin (n + 1) → ℤ) → ℤ),
      1 ≤ m ∧
      Specs.AlternatingLabel.IsOddLabel m n lam ∧
      Specs.AlternatingLabel.NoComplementaryEdge m n lam ∧
      (∀ v : Fin (n + 1) → ℤ, Specs.CubeTriangulation.onGridSphere m v → (lam v).natAbs ≤ n) :=
  Impl.Topology.DiscreteReduction.exists_bounded_odd_label_of_no_antipodal n hn f hf hno
