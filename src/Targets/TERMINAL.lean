import BorsukUlam.Specs.BorsukUlam
import BorsukUlam.Impl.BorsukUlam

/-- Locked acceptance target for the Borsuk–Ulam theorem (`Specs.BorsukUlam.BorsukUlamStatement`):
for every non-negative integer `n` and every continuous function `f : S^n → ℝ^n`,
there exists a point `x ∈ S^n` such that `f x = f (-x)`. -/
theorem verify_terminal (n : ℕ)
    (f : Specs.BorsukUlam.UnitSphere n → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) :
    ∃ x : Specs.BorsukUlam.UnitSphere n,
      f x = f (Specs.BorsukUlam.antipodal x) :=
  Impl.BorsukUlam.borsuk_ulam n f hf
