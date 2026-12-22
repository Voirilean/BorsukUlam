import BorsukUlam.Specs.CubeTriangulation
import BorsukUlam.Impl.CubeTriangulation.Pseudomanifold

/-- Every `k`-simplex on the equator `E^{k+1} ⊂ H_+^{k+1}` is contained in
exact `1` upper-hemisphere `(k + 1)`-simplex. -/
theorem verify_c01_equator {m k : ℕ} (hm : 1 ≤ m)
    {τ : Finset (Fin (k + 2) → ℤ)}
    (hτ : τ ∈ Specs.CubeTriangulation.equatorSimplices m (k + 1) k) :
    (Specs.CubeTriangulation.upperCofacets m k τ).card = 1 :=
  Impl.CubeTriangulation.Pseudomanifold.upperCofacets_card_of_equator hm hτ

/-- Every `k`-simplex in the upper hemisphere `H_+^{k+1}` not lying in the equator
is contained in exactly `2` upper-hemisphere `(k + 1)`-simplices. -/
theorem verify_c01_interior {m k : ℕ} (hm : 1 ≤ m)
    {τ : Finset (Fin (k + 2) → ℤ)}
    (hτ : τ ∈ Specs.CubeTriangulation.upperHemiSimplices m (k + 1) k)
    (hneq : τ ∉ Specs.CubeTriangulation.equatorSimplices m (k + 1) k) :
    (Specs.CubeTriangulation.upperCofacets m k τ).card = 2 :=
  Impl.CubeTriangulation.Pseudomanifold.upperCofacets_card_of_not_equator hm hτ hneq
