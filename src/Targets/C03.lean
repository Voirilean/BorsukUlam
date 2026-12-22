import BorsukUlam.Specs.AlternatingLabel
import BorsukUlam.Impl.CubeTriangulation.Hemispheres

/-- Positive alternating `(k + 1)`-simplices on `S_m^{k+1}` split disjointly
into upper-hemisphere and lower-hemisphere simplices. -/
theorem verify_c03_decomp {m k : ℕ} (hm : 1 ≤ m) (lam : (Fin (k + 2) → ℤ) → ℤ) :
    (Specs.AlternatingLabel.posAltSimplices m (k + 1) lam).card =
      (Specs.AlternatingLabel.upperPosAltSimplices m (k + 1) lam).card +
      (Specs.AlternatingLabel.lowerPosAltSimplices m (k + 1) lam).card :=
  Impl.CubeTriangulation.Hemispheres.card_posAltSimplices_eq_upper_add_lower hm lam

/-- For an odd labeling, the antipodal bijection identifies positive alternating
simplices in the lower hemisphere with negative alternating simplices in the upper hemisphere. -/
theorem verify_c03_antipodal {m k : ℕ} (hm : 1 ≤ m) (lam : (Fin (k + 2) → ℤ) → ℤ)
    (hodd : Specs.AlternatingLabel.IsOddLabel m (k + 1) lam) :
    (Specs.AlternatingLabel.lowerPosAltSimplices m (k + 1) lam).card =
      (Specs.AlternatingLabel.upperNegAltSimplices m (k + 1) lam).card :=
  Impl.CubeTriangulation.Hemispheres.card_lowerPosAlt_eq_upperNegAlt hm lam hodd

/-- Restricting a labeling to the equator via `liftEquator` preserves oddness and
the no-complementary-edge property, and preserves the count of positive alternating facets. -/
theorem verify_c03_equator {m k : ℕ} (hm : 1 ≤ m) (lam : (Fin (k + 2) → ℤ) → ℤ)
    (hodd : Specs.AlternatingLabel.IsOddLabel m (k + 1) lam)
    (hnc : Specs.AlternatingLabel.NoComplementaryEdge m (k + 1) lam) :
    let lam' : (Fin (k + 1) → ℤ) → ℤ := fun v => lam (Specs.CubeTriangulation.liftEquator v)
    Specs.AlternatingLabel.IsOddLabel m k lam' ∧
    Specs.AlternatingLabel.NoComplementaryEdge m k lam' ∧
    (Specs.AlternatingLabel.equatorPosAltFacets m k lam).card =
      (Specs.AlternatingLabel.posAltSimplices m k lam').card :=
  Impl.CubeTriangulation.Hemispheres.equator_restrict_preserves_and_card_eq hm lam hodd hnc

/-- Base case `k = 0`: an odd labeling on `S_m^0 = {-m, +m}` has exactly one
positive alternating `0`-simplex. -/
theorem verify_c03_zero {m : ℕ} (hm : 1 ≤ m) (lam : (Fin 1 → ℤ) → ℤ)
    (hodd : Specs.AlternatingLabel.IsOddLabel m 0 lam) :
    (Specs.AlternatingLabel.posAltSimplices m 0 lam).card = 1 :=
  Impl.CubeTriangulation.Hemispheres.card_posAltSimplices_zero hm lam hodd
