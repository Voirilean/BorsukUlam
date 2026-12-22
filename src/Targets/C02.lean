import BorsukUlam.Specs.AlternatingLabel
import BorsukUlam.Impl.Combinatorics.AlternatingParity

/-- For a `(k + 1)`-simplex with non-zero labels and no complementary pair,
the number of positive alternating `k`-facets is odd iff the simplex itself
is positive or negative alternating. -/
theorem verify_c02_parity {α : Type*} [DecidableEq α] {k : ℕ}
    (lam : α → ℤ) (σ : Finset α)
    (hcard : σ.card = k + 2)
    (hnz : ∀ v ∈ σ, lam v ≠ 0)
    (hnc : ∀ u ∈ σ, ∀ v ∈ σ, lam u ≠ -lam v) :
    Odd (Specs.AlternatingLabel.posAltFacets k lam σ).card ↔
      Specs.AlternatingLabel.IsPosAlt (k + 1) (σ.image lam) ∨
      Specs.AlternatingLabel.IsNegAlt (k + 1) (σ.image lam) :=
  Impl.Combinatorics.AlternatingParity.odd_card_posAltFacets_iff lam σ hcard hnz hnc

/-- A label set cannot be simultaneously positive alternating and negative alternating. -/
theorem verify_c02_disjoint {r : ℕ} {S : Finset ℤ} :
    ¬ (Specs.AlternatingLabel.IsPosAlt r S ∧ Specs.AlternatingLabel.IsNegAlt r S) :=
  Impl.Combinatorics.AlternatingParity.not_posAlt_and_negAlt

/-- Pigeonhole bound: a positive alternating label set of dimension `r` whose labels
have absolute value at most `n` satisfies `r + 1 ≤ n`. -/
theorem verify_c02_bound {r n : ℕ} {S : Finset ℤ}
    (hpos : Specs.AlternatingLabel.IsPosAlt r S)
    (hb : ∀ z ∈ S, z.natAbs ≤ n) :
    r + 1 ≤ n :=
  Impl.Combinatorics.AlternatingParity.card_le_of_posAlt_natAbs_le hpos hb
