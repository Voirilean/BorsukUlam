import Targets.C01
import Targets.C02
import Targets.C03
import BorsukUlam.Impl.Combinatorics.KyFan

/-- **Ky Fan's Combinatorial Lemma** on the reflected Kuhn triangulation of `S_m^n`:
any odd labeling without complementary edges has an odd number of positive alternating
`n`-simplices. -/
theorem verify_c04_kyfan {n m : ℕ} (hm : 1 ≤ m) (lam : (Fin (n + 1) → ℤ) → ℤ)
    (hodd : Specs.AlternatingLabel.IsOddLabel m n lam)
    (hnc : Specs.AlternatingLabel.NoComplementaryEdge m n lam) :
    Odd (Specs.AlternatingLabel.posAltSimplices m n lam).card :=
  Impl.Combinatorics.KyFan.odd_card_posAltSimplices hm lam hodd hnc

/-- **Discrete Borsuk–Ulam / Tucker Corollary**:
there is no odd labeling of `S_m^n` into `{±1, ..., ±n}` without complementary edges. -/
theorem verify_c04_no_bounded {n m : ℕ} (hm : 1 ≤ m) (lam : (Fin (n + 1) → ℤ) → ℤ)
    (hodd : Specs.AlternatingLabel.IsOddLabel m n lam)
    (hnc : Specs.AlternatingLabel.NoComplementaryEdge m n lam)
    (hb : ∀ v : Fin (n + 1) → ℤ, Specs.CubeTriangulation.onGridSphere m v → (lam v).natAbs ≤ n) :
    False :=
  Impl.Combinatorics.KyFan.no_bounded_odd_label hm lam hodd hnc hb
