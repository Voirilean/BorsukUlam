import BorsukUlam.Specs.AlternatingLabel
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace Impl.Combinatorics.AlternatingParity

open Specs.AlternatingLabel

private lemma sgn_mul_neg_one_pow_natAbs {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) (i a : ℕ) :
    (sgn * (-1 : ℤ) ^ i * (a : ℤ)).natAbs = a := by
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
  rcases hsgn with rfl | rfl <;> simp

private lemma alt_map_injective {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) {r : ℕ}
    {a : Fin (r + 1) → ℕ} (ha : StrictMono a) :
    Function.Injective (fun i : Fin (r + 1) => sgn * (-1 : ℤ) ^ (i : ℕ) * (a i : ℤ)) := by
  intro i j hij
  have hnat : (sgn * (-1 : ℤ) ^ (i : ℕ) * (a i : ℤ)).natAbs =
      (sgn * (-1 : ℤ) ^ (j : ℕ) * (a j : ℤ)).natAbs := congrArg Int.natAbs hij
  rw [sgn_mul_neg_one_pow_natAbs hsgn, sgn_mul_neg_one_pow_natAbs hsgn] at hnat
  exact ha.injective hnat

private lemma card_eq_of_isAltWithSign {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) {r : ℕ}
    {S : Finset ℤ} (h : IsAltWithSign sgn r S) : S.card = r + 1 := by
  rcases h with ⟨a, ha, _, rfl⟩
  rw [Finset.card_image_of_injective _ (alt_map_injective hsgn ha), Finset.card_fin]

private lemma strictMono_image_eq_imp {m : ℕ} {a b : Fin m → ℕ}
    (ha : StrictMono a) (hb : StrictMono b)
    (hab : Finset.univ.image a = Finset.univ.image b) : a = b := by
  have card_lt : ∀ (f : Fin m → ℕ), StrictMono f → ∀ i : Fin m,
      ((Finset.univ.image f).filter (· < f i)).card = (i : ℕ) := by
    intro f hf i
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
    have hfilter : Finset.univ.filter (fun j : Fin m => f j < f i) = Finset.Iio i := by
      ext j
      simp [hf.lt_iff_lt]
    rw [hfilter, Fin.card_Iio]
  funext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (Finset.univ.image a).filter (· < a i) ⊂
        (Finset.univ.image b).filter (· < b i) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨a i, ?_, ?_⟩
        · rw [← hab]
          simp [hlt]
        · simp
      · intro x hx
        rw [← hab]
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hlt⟩
    have hcard := Finset.card_lt_card hsub
    rw [card_lt a ha i, card_lt b hb i] at hcard
    exact lt_irrefl _ hcard
  · have hsub : (Finset.univ.image b).filter (· < b i) ⊂
        (Finset.univ.image a).filter (· < a i) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b i, ?_, ?_⟩
        · rw [hab]
          simp [hgt]
        · simp
      · intro x hx
        rw [hab]
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hgt⟩
    have hcard := Finset.card_lt_card hsub
    rw [card_lt a ha i, card_lt b hb i] at hcard
    exact lt_irrefl _ hcard

private lemma natAbs_image_of_isAltWithSign {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) {r : ℕ}
    {S : Finset ℤ} {a : Fin (r + 1) → ℕ}
    (hS : S = Finset.univ.image (fun i : Fin (r + 1) => sgn * (-1 : ℤ) ^ (i : ℕ) * (a i : ℤ))) :
    S.image Int.natAbs = Finset.univ.image a := by
  subst hS
  ext n
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (sgn_mul_neg_one_pow_natAbs hsgn i (a i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨sgn * (-1 : ℤ) ^ (i : ℕ) * (a i : ℤ), ⟨i, rfl⟩, sgn_mul_neg_one_pow_natAbs hsgn i (a i)⟩

private lemma no_comp_of_isAltWithSign {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) {r : ℕ}
    {S : Finset ℤ} (h : IsAltWithSign sgn r S) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ -y := by
  rcases h with ⟨a, ha, hpos, rfl⟩
  intro x hx y hy hxy
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  rcases hx with ⟨i, rfl⟩
  rcases hy with ⟨j, rfl⟩
  have hnat : (sgn * (-1 : ℤ) ^ (i : ℕ) * (a i : ℤ)).natAbs =
      (-(sgn * (-1 : ℤ) ^ (j : ℕ) * (a j : ℤ))).natAbs := congrArg Int.natAbs hxy
  rw [Int.natAbs_neg, sgn_mul_neg_one_pow_natAbs hsgn, sgn_mul_neg_one_pow_natAbs hsgn] at hnat
  have hij : i = j := ha.injective hnat
  subst hij
  have hpos_i : (0 : ℤ) < (a i : ℤ) := Int.natCast_pos.mpr (hpos i)
  have hnz : sgn * (-1 : ℤ) ^ (i : ℕ) * (a i : ℤ) ≠ 0 := by
    apply mul_ne_zero
    · rcases hsgn with rfl | rfl <;> simp [pow_ne_zero]
    · exact ne_of_gt hpos_i
  omega

/-- A label set cannot be simultaneously positive alternating and negative alternating. -/
theorem not_posAlt_and_negAlt {r : ℕ} {S : Finset ℤ} :
    ¬ (IsPosAlt r S ∧ IsNegAlt r S) := by
  rintro ⟨hpos, hneg⟩
  have hnc := no_comp_of_isAltWithSign (Or.inl rfl) hpos
  rcases hpos with ⟨a, ha, _, hSa⟩
  rcases hneg with ⟨b, hb, _, hSb⟩
  have hab_img : Finset.univ.image a = Finset.univ.image b := by
    rw [← natAbs_image_of_isAltWithSign (Or.inl rfl) hSa,
      ← natAbs_image_of_isAltWithSign (Or.inr rfl) hSb]
  have hab : a = b := strictMono_image_eq_imp ha hb hab_img
  subst hab
  let i0 : Fin (r + 1) := 0
  have hx : (a i0 : ℤ) ∈ S := by
    rw [hSa]
    refine Finset.mem_image.mpr ⟨i0, Finset.mem_univ i0, ?_⟩
    simp [i0]
  have hy : -(a i0 : ℤ) ∈ S := by
    rw [hSb]
    refine Finset.mem_image.mpr ⟨i0, Finset.mem_univ i0, ?_⟩
    simp [i0]
  exact hnc (-(a i0 : ℤ)) hy (a i0 : ℤ) hx rfl

/-- Pigeonhole bound: a positive alternating label set of dimension `r` whose labels
have absolute value at most `n` satisfies `r + 1 ≤ n`. -/
theorem card_le_of_posAlt_natAbs_le {r n : ℕ} {S : Finset ℤ}
    (hpos : IsPosAlt r S)
    (hb : ∀ z ∈ S, z.natAbs ≤ n) :
    r + 1 ≤ n := by
  rcases hpos with ⟨a, ha, hpos_a, rfl⟩
  have hsub : Finset.univ.image a ⊆ Finset.Icc 1 n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
    rw [Finset.mem_Icc]
    refine ⟨hpos_a i, ?_⟩
    have hz := hb (1 * (-1 : ℤ) ^ (i : ℕ) * (a i : ℤ)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rwa [sgn_mul_neg_one_pow_natAbs (Or.inl rfl) (i : ℕ) (a i)] at hz
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ ha.injective, Finset.card_fin, Nat.card_Icc] at hcard
  omega

private lemma sgn_good_parity_aux {k : ℕ} (sgn : Fin (k + 2) → ℤ)
    (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1) :
    let Good : Fin (k + 2) → Prop := fun j =>
      ∀ i : Fin (k + 1), sgn (j.succAbove i) = (-1 : ℤ) ^ (i : ℕ)
    Odd (Finset.univ.filter Good).card ↔
      (∀ i : Fin (k + 2), sgn i = (-1 : ℤ) ^ (i : ℕ)) ∨
      (∀ i : Fin (k + 2), sgn i = -((-1 : ℤ) ^ (i : ℕ))) := by
  intro Good
  by_cases hpos : ∀ i : Fin (k + 2), sgn i = (-1 : ℤ) ^ (i : ℕ)
  · suffices hset : Finset.univ.filter Good = {Fin.last (k + 1)} by
      simp [hpos, hset]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      have hlt : (j : ℕ) < k + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
        (fun heq => hne (Fin.ext heq))
      let i : Fin (k + 1) := ⟨j, hlt⟩
      have hgood := hj i
      have hsucc : j.succAbove i = i.succ := by
        apply Fin.succAbove_of_le_castSucc
        simp [i]
      rw [hsucc, hpos] at hgood
      simp only [Fin.val_succ, i, pow_succ] at hgood
      rcases neg_one_pow_eq_or ℤ (j : ℕ) with hp | hp <;> simp [hp] at hgood
    · rintro rfl i
      rw [Fin.succAbove_last, hpos]
      simp
  · by_cases hneg : ∀ i : Fin (k + 2), sgn i = -((-1 : ℤ) ^ (i : ℕ))
    · suffices hset : Finset.univ.filter Good = {0} by
        simp [hneg, hset]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        by_contra hne
        have hposj : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun heq => hne (Fin.ext heq))
        have hgood := hj 0
        have hcast : j.succAbove 0 = (0 : Fin (k + 2)) := by
          apply Fin.succAbove_of_castSucc_lt
          exact Fin.lt_def.mpr hposj
        rw [hcast, hneg] at hgood
        simp at hgood
      · rintro rfl i
        rw [Fin.succAbove_zero, hneg]
        simp [pow_succ]
    · suffices hnot : ¬ Odd (Finset.univ.filter Good).card by
        simp [hpos, hneg, hnot]
      rcases (Finset.univ.filter Good).eq_empty_or_nonempty with hemp | ⟨j0, hj0⟩
      · simp [hemp]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0
        have hbelow : ∀ t : Fin (k + 2), (t : ℕ) < (j0 : ℕ) → sgn t = (-1 : ℤ) ^ (t : ℕ) := by
          intro t ht
          have htlt : (t : ℕ) < k + 1 := lt_of_lt_of_le ht (Nat.lt_succ_iff.mp j0.isLt)
          let i : Fin (k + 1) := ⟨t, htlt⟩
          have hcast : j0.succAbove i = t := by
            have := Fin.succAbove_of_castSucc_lt j0 i (Fin.lt_def.mpr ht)
            simpa [i] using this
          simpa [i, hcast] using hj0 i
        have habove : ∀ t : Fin (k + 2), (j0 : ℕ) < (t : ℕ) →
            sgn t = -((-1 : ℤ) ^ (t : ℕ)) := by
          intro t ht
          have ht1 : 1 ≤ (t : ℕ) := lt_of_le_of_lt (Nat.zero_le _) ht
          have htlt : (t : ℕ) - 1 < k + 1 := by omega
          let i : Fin (k + 1) := ⟨(t : ℕ) - 1, htlt⟩
          have hsucc : j0.succAbove i = t := by
            have hle : j0 ≤ i.castSucc := by
              rw [Fin.le_def]
              simp [i]
              omega
            have := Fin.succAbove_of_le_castSucc j0 i hle
            ext
            simpa [i, Nat.sub_add_cancel ht1] using congrArg Fin.val this
          have hi := hj0 i
          rw [hsucc] at hi
          rw [hi]
          have hpow : (-1 : ℤ) ^ ((t : ℕ) - 1 + 1) = (-1 : ℤ) ^ (t : ℕ) := by
            rw [Nat.sub_add_cancel ht1]
          rw [← hpow, pow_succ]
          ring
        have hj0_cases : sgn j0 = (-1 : ℤ) ^ (j0 : ℕ) ∨ sgn j0 = -((-1 : ℤ) ^ (j0 : ℕ)) := by
          rcases hsgn j0 with h1 | h1 <;>
            rcases neg_one_pow_eq_or ℤ (j0 : ℕ) with h2 | h2 <;>
            simp [h1, h2]
        rcases hj0_cases with hj0_pos | hj0_neg
        · have hj0_lt : (j0 : ℕ) < k + 1 := by
            by_contra hge
            have hj0_eq : (j0 : ℕ) = k + 1 := by omega
            apply hpos
            intro t
            rcases lt_or_eq_of_le (show (t : ℕ) ≤ (j0 : ℕ) by omega) with hlt | heq
            · exact hbelow t hlt
            · have : t = j0 := Fin.ext heq
              subst this; exact hj0_pos
          let j1 : Fin (k + 2) := ⟨(j0 : ℕ) + 1, by omega⟩
          have hne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j1] at this
          have hj1 : Good j1 := by
            intro i
            by_cases hi_lt : (i : ℕ) < (j0 : ℕ)
            · have hcast : j1.succAbove i = i.castSucc :=
                Fin.succAbove_of_castSucc_lt j1 i (Fin.lt_def.mpr (by simp [j1]; omega))
              rw [hcast]
              exact hbelow i.castSucc hi_lt
            · by_cases hi_eq : (i : ℕ) = (j0 : ℕ)
              · have hcast : j1.succAbove i = j0 := by
                  have := Fin.succAbove_of_castSucc_lt j1 i (Fin.lt_def.mpr (by simp [j1, hi_eq]))
                  ext; simpa [hi_eq] using congrArg Fin.val this
                rw [hcast, hj0_pos, hi_eq]
              · have hi_gt : (j0 : ℕ) < (i : ℕ) := by omega
                have hsucc : j1.succAbove i = i.succ :=
                  Fin.succAbove_of_le_castSucc j1 i (Fin.le_def.mpr (by simp [j1]; omega))
                rw [hsucc, habove i.succ (by simp; omega)]
                simp [pow_succ]
          have hset : Finset.univ.filter Good = {j0, j1} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hj
              by_contra hnotmem
              push_neg at hnotmem
              rcases lt_or_gt_of_ne hnotmem.1 with hlt | hgt
              · let i : Fin (k + 1) := ⟨j, by omega⟩
                have hsucc : j.succAbove i = i.succ :=
                  Fin.succAbove_of_le_castSucc j i (Fin.le_def.mpr (by simp [i]))
                have hgood := hj i
                rw [hsucc] at hgood
                have hval : sgn i.succ = (-1 : ℤ) ^ (i.succ : ℕ) := by
                  rcases lt_or_eq_of_le (show (i.succ : ℕ) ≤ (j0 : ℕ) by simp [i]; omega) with h | h
                  · exact hbelow i.succ h
                  · have : i.succ = j0 := Fin.ext h
                    rw [this, hj0_pos, ← h]
                rw [hval] at hgood
                simp only [Fin.val_succ, i, pow_succ] at hgood
                rcases neg_one_pow_eq_or ℤ (j : ℕ) with hp | hp <;> simp [hp] at hgood
              · have hj_lt := j.isLt
                have hne_j1 : (j : ℕ) ≠ (j0 : ℕ) + 1 := fun heq => hnotmem.2 (Fin.ext (by simpa [j1] using heq))
                have hgt1 : (j1 : ℕ) < (j : ℕ) := by
                  change (j0 : ℕ) + 1 < (j : ℕ)
                  omega
                let i : Fin (k + 1) := ⟨(j0 : ℕ) + 1, by omega⟩
                have hcast : j.succAbove i = j1 := by
                  have := Fin.succAbove_of_castSucc_lt j i (Fin.lt_def.mpr (by change (j0 : ℕ) + 1 < (j : ℕ); omega))
                  ext; simpa [i, j1] using congrArg Fin.val this
                have hgood := hj i
                rw [hcast, habove j1 (by dsimp [j1]; omega)] at hgood
                simp only [i] at hgood
                rcases neg_one_pow_eq_or ℤ ((j0 : ℕ) + 1) with hp | hp <;> simp [j1, hp] at hgood
            · rintro (rfl | rfl)
              · exact hj0
              · exact hj1
          rw [hset, Finset.card_pair hne]
          decide
        · have hj0_gt : 0 < (j0 : ℕ) := by
            by_contra hle
            have hj0_eq : (j0 : ℕ) = 0 := by omega
            apply hneg
            intro t
            rcases eq_or_lt_of_le (show (j0 : ℕ) ≤ (t : ℕ) by omega) with heq | hlt
            · have : t = j0 := Fin.ext heq.symm
              subst this; exact hj0_neg
            · exact habove t hlt
          let j1 : Fin (k + 2) := ⟨(j0 : ℕ) - 1, by omega⟩
          have hne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j1] at this; omega
          have hj1 : Good j1 := by
            intro i
            have hi_lt_top := i.isLt
            by_cases hi_lt : (i : ℕ) < (j1 : ℕ)
            · have hcast : j1.succAbove i = i.castSucc :=
                Fin.succAbove_of_castSucc_lt j1 i (Fin.lt_def.mpr hi_lt)
              rw [hcast]
              exact hbelow i.castSucc (by dsimp [j1] at hi_lt; change (i : ℕ) < (j0 : ℕ); omega)
            · by_cases hi_eq : (i : ℕ) = (j1 : ℕ)
              · have hsucc : j1.succAbove i = j0 := by
                  have hle : j1 ≤ i.castSucc := Fin.le_def.mpr (by change (j1 : ℕ) ≤ (i : ℕ); omega)
                  have h1 := Fin.succAbove_of_le_castSucc j1 i hle
                  ext
                  rw [h1, Fin.val_succ]
                  dsimp [j1] at hi_eq
                  omega
                rw [hsucc, hj0_neg, hi_eq]
                dsimp [j1]
                have hpow : (-1 : ℤ) ^ ((j0 : ℕ) - 1 + 1) = (-1 : ℤ) ^ (j0 : ℕ) := by
                  rw [Nat.sub_add_cancel hj0_gt]
                rw [← hpow, pow_succ]
                ring
              · have hi_gt : (j1 : ℕ) < (i : ℕ) := by omega
                have hsucc : j1.succAbove i = i.succ :=
                  Fin.succAbove_of_le_castSucc j1 i (Fin.le_def.mpr (by change (j1 : ℕ) ≤ (i : ℕ); omega))
                rw [hsucc, habove i.succ (by dsimp [j1] at hi_gt; rw [Fin.val_succ]; omega)]
                simp [pow_succ]
          have hset : Finset.univ.filter Good = {j0, j1} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hj
              by_contra hnotmem
              push_neg at hnotmem
              rcases lt_or_gt_of_ne hnotmem.1 with hlt | hgt
              · have hlt1 : (j : ℕ) < (j1 : ℕ) := by
                  have : (j : ℕ) ≠ (j1 : ℕ) := fun heq => hnotmem.2 (Fin.ext heq)
                  dsimp [j1] at this ⊢; omega
                let i : Fin (k + 1) := ⟨j, by have := j0.isLt; dsimp [j1] at hlt1; omega⟩
                have hsucc : j.succAbove i = i.succ :=
                  Fin.succAbove_of_le_castSucc j i (Fin.le_def.mpr (by simp [i]))
                have hgood := hj i
                rw [hsucc, hbelow i.succ (by simp only [Fin.val_succ, i]; dsimp [j1] at hlt1; omega)] at hgood
                simp only [Fin.val_succ, i, pow_succ] at hgood
                rcases neg_one_pow_eq_or ℤ (j : ℕ) with hp | hp <;> simp [hp] at hgood
              · have hj_lt := j.isLt
                let i : Fin (k + 1) := ⟨(j0 : ℕ), by omega⟩
                have hcast : j.succAbove i = j0 := by
                  have := Fin.succAbove_of_castSucc_lt j i (Fin.lt_def.mpr (by simpa [i] using hgt))
                  ext; simpa [i] using congrArg Fin.val this
                have hgood := hj i
                rw [hcast, hj0_neg] at hgood
                simp only [i] at hgood
                rcases neg_one_pow_eq_or ℤ (j0 : ℕ) with hp | hp <;> simp [hp] at hgood
            · rintro (rfl | rfl)
              · exact hj0
              · exact hj1
          rw [hset, Finset.card_pair hne]
          decide

open Classical in
private lemma odd_card_posAlt_erase_iff_finset {k : ℕ} (L : Finset ℤ)
    (hcard : L.card = k + 2)
    (hnz : ∀ z ∈ L, z ≠ 0)
    (hnc : ∀ x ∈ L, ∀ y ∈ L, x ≠ -y) :
    Odd (L.filter (fun z => IsPosAlt k (L.erase z))).card ↔
      IsPosAlt (k + 1) L ∨ IsNegAlt (k + 1) L := by
  let A : Finset ℕ := L.image Int.natAbs
  have hinj_abs : Set.InjOn Int.natAbs L := by
    intro x hx y hy hxy
    rcases Int.natAbs_eq_natAbs_iff.mp hxy with h | h
    · exact h
    · exact absurd h (hnc x hx y hy)
  have hAcard : A.card = k + 2 := by
    rw [Finset.card_image_of_injOn hinj_abs, hcard]
  let aEmb := A.orderEmbOfFin hAcard
  let a : Fin (k + 2) → ℕ := fun i => aEmb i
  have ha_mono : StrictMono a := aEmb.strictMono
  have ha_mem : ∀ i : Fin (k + 2), a i ∈ A := fun i => Finset.orderEmbOfFin_mem A hAcard i
  have ha_img : Finset.univ.image a = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
      exact ha_mem i
    · rw [Finset.card_image_of_injective _ ha_mono.injective, Finset.card_fin, hAcard]
  have ha_pos : ∀ i : Fin (k + 2), 0 < a i := by
    intro i
    rcases Finset.mem_image.mp (ha_mem i) with ⟨z, hz, hza⟩
    rw [← hza]
    exact Int.natAbs_pos.mpr (hnz z hz)
  let sgn : Fin (k + 2) → ℤ := fun i => if (a i : ℤ) ∈ L then 1 else -1
  have hsgn_or : ∀ i, sgn i = 1 ∨ sgn i = -1 := by
    intro i; dsimp [sgn]; split_ifs <;> simp
  let φ : Fin (k + 2) → ℤ := fun i => sgn i * (a i : ℤ)
  have hφ_mem : ∀ i, φ i ∈ L := by
    intro i
    rcases Finset.mem_image.mp (ha_mem i) with ⟨z, hz, hza⟩
    rcases Int.natAbs_eq (z) with hzpos | hzneg
    · have hpos_mem : (a i : ℤ) ∈ L := by rwa [← hza, ← hzpos]
      simp [φ, sgn, hpos_mem]
    · have hneg_mem : -(a i : ℤ) ∈ L := by
        have : z = -(a i : ℤ) := by rw [← hza]; exact hzneg
        rwa [← this]
      have hnot : (a i : ℤ) ∉ L := by
        intro hpos_mem
        exact hnc (a i : ℤ) hpos_mem (-(a i : ℤ)) hneg_mem (by ring)
      simpa [φ, sgn, hnot] using hneg_mem
  have hφ_abs : ∀ i, (φ i).natAbs = a i := by
    intro i
    dsimp [φ]
    rw [Int.natAbs_mul]
    rcases hsgn_or i with h1 | h1 <;> simp [h1]
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hnat : (φ i).natAbs = (φ j).natAbs := congrArg Int.natAbs hij
    rw [hφ_abs, hφ_abs] at hnat
    exact ha_mono.injective hnat
  have hφ_img : Finset.univ.image φ = L := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact hφ_mem i
    · rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_fin, hcard]
  have hcard_filter : (L.filter (fun z => IsPosAlt k (L.erase z))).card =
      (Finset.univ.filter (fun j : Fin (k + 2) =>
        ∀ i : Fin (k + 1), sgn (j.succAbove i) = (-1 : ℤ) ^ (i : ℕ))).card := by
    have heq_filter : L.filter (fun z => IsPosAlt k (L.erase z)) =
        (Finset.univ.filter (fun j : Fin (k + 2) =>
          IsPosAlt k (L.erase (φ j)))).image φ := by
      rw [← hφ_img]
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hj⟩
    rw [heq_filter, Finset.card_image_of_injective _ hφ_inj]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hLerase : L.erase (φ j) =
        Finset.univ.image (fun i : Fin (k + 1) => φ (j.succAbove i)) := by
      rw [← hφ_img]
      ext z
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, ⟨t, rfl⟩⟩
        have htj : t ≠ j := fun h => hne (congrArg φ h)
        rcases Fin.exists_succAbove_eq htj with ⟨i, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨fun h => Fin.succAbove_ne j i (hφ_inj h), ⟨j.succAbove i, rfl⟩⟩
    rw [hLerase]
    constructor
    · intro hpos_erase
      rcases hpos_erase with ⟨b, hb_mono, _, hb_img⟩
      have hab_img : Finset.univ.image b = Finset.univ.image (fun i : Fin (k + 1) => a (j.succAbove i)) := by
        rw [← natAbs_image_of_isAltWithSign (Or.inl rfl) hb_img]
        ext n
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, (hφ_abs (j.succAbove i)).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨φ (j.succAbove i), ⟨i, rfl⟩, hφ_abs (j.succAbove i)⟩
      have hba : b = fun i => a (j.succAbove i) :=
        strictMono_image_eq_imp hb_mono (ha_mono.comp (Fin.strictMono_succAbove j)) hab_img
      intro i
      have hmem : (1 : ℤ) * (-1 : ℤ) ^ (i : ℕ) * (b i : ℤ) ∈
          Finset.univ.image (fun t : Fin (k + 1) => φ (j.succAbove t)) := by
        rw [hb_img]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
      have hnat : (φ (j.succAbove t)).natAbs =
          ((1 : ℤ) * (-1 : ℤ) ^ (i : ℕ) * (b i : ℤ)).natAbs := congrArg Int.natAbs ht
      rw [hφ_abs, sgn_mul_neg_one_pow_natAbs (Or.inl rfl), hba] at hnat
      have hti : t = i := (ha_mono.comp (Fin.strictMono_succAbove j)).injective hnat
      subst hti
      dsimp [φ] at ht
      rw [hba] at ht
      have hanz : (a (j.succAbove t) : ℤ) ≠ 0 :=
        Int.natCast_ne_zero.mpr (ne_of_gt (ha_pos (j.succAbove t)))
      have hmul := mul_right_cancel₀ hanz ht
      simpa using hmul
    · intro hgood
      refine ⟨fun i => a (j.succAbove i), ha_mono.comp (Fin.strictMono_succAbove j),
        fun i => ha_pos (j.succAbove i), ?_⟩
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, by simp [φ, hgood i]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, by simp [φ, hgood i]⟩
  have hpos_iff : IsPosAlt (k + 1) L ↔ ∀ i : Fin (k + 2), sgn i = (-1 : ℤ) ^ (i : ℕ) := by
    constructor
    · rintro ⟨b, hb_mono, _, hb_img⟩
      have hab_img : Finset.univ.image b = Finset.univ.image a := by
        rw [← natAbs_image_of_isAltWithSign (Or.inl rfl) hb_img, ha_img]
      have hba : b = a := strictMono_image_eq_imp hb_mono ha_mono hab_img
      intro i
      have hmem : (1 : ℤ) * (-1 : ℤ) ^ (i : ℕ) * (b i : ℤ) ∈ L := by
        rw [hb_img]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [← hφ_img] at hmem
      rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
      have hnat : (φ t).natAbs = ((1 : ℤ) * (-1 : ℤ) ^ (i : ℕ) * (b i : ℤ)).natAbs :=
        congrArg Int.natAbs ht
      rw [hφ_abs, sgn_mul_neg_one_pow_natAbs (Or.inl rfl), hba] at hnat
      have hti : t = i := ha_mono.injective hnat
      subst hti
      dsimp [φ] at ht
      rw [hba] at ht
      have hanz : (a t : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt (ha_pos t))
      simpa using mul_right_cancel₀ hanz ht
    · intro hgood
      refine ⟨a, ha_mono, ha_pos, ?_⟩
      rw [← hφ_img]
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by simp [φ, hgood i]⟩
  have hneg_iff : IsNegAlt (k + 1) L ↔ ∀ i : Fin (k + 2), sgn i = -((-1 : ℤ) ^ (i : ℕ)) := by
    constructor
    · rintro ⟨b, hb_mono, _, hb_img⟩
      have hab_img : Finset.univ.image b = Finset.univ.image a := by
        rw [← natAbs_image_of_isAltWithSign (Or.inr rfl) hb_img, ha_img]
      have hba : b = a := strictMono_image_eq_imp hb_mono ha_mono hab_img
      intro i
      have hmem : (-1 : ℤ) * (-1 : ℤ) ^ (i : ℕ) * (b i : ℤ) ∈ L := by
        rw [hb_img]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [← hφ_img] at hmem
      rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
      have hnat : (φ t).natAbs = ((-1 : ℤ) * (-1 : ℤ) ^ (i : ℕ) * (b i : ℤ)).natAbs :=
        congrArg Int.natAbs ht
      rw [hφ_abs, sgn_mul_neg_one_pow_natAbs (Or.inr rfl), hba] at hnat
      have hti : t = i := ha_mono.injective hnat
      subst hti
      dsimp [φ] at ht
      rw [hba] at ht
      have hanz : (a t : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt (ha_pos t))
      simpa using mul_right_cancel₀ hanz ht
    · intro hgood
      refine ⟨a, ha_mono, ha_pos, ?_⟩
      rw [← hφ_img]
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by simp [φ, hgood i]⟩
  rw [hcard_filter, hpos_iff, hneg_iff]
  exact sgn_good_parity_aux sgn hsgn_or

open Classical in
/-- For a `(k + 1)`-simplex with non-zero labels and no complementary pair,
the number of positive alternating `k`-facets is odd iff the simplex itself
is positive or negative alternating. -/
theorem odd_card_posAltFacets_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (lam : α → ℤ) (σ : Finset α)
    (hcard : σ.card = k + 2)
    (hnz : ∀ v ∈ σ, lam v ≠ 0)
    (hnc : ∀ u ∈ σ, ∀ v ∈ σ, lam u ≠ -lam v) :
    Odd (posAltFacets k lam σ).card ↔
      IsPosAlt (k + 1) (σ.image lam) ∨ IsNegAlt (k + 1) (σ.image lam) := by
  by_cases himg : (σ.image lam).card = k + 2
  · have hinj : Set.InjOn lam σ := by
      apply Finset.card_image_iff.mp
      rw [himg, hcard]
    have hLnz : ∀ z ∈ σ.image lam, z ≠ 0 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
      exact hnz v hv
    have hLnc : ∀ x ∈ σ.image lam, ∀ y ∈ σ.image lam, x ≠ -y := by
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      exact hnc u hu v hv
    have hfilter_card : (posAltFacets k lam σ).card =
        ((σ.image lam).filter (fun z => IsPosAlt k ((σ.image lam).erase z))).card := by
      have herase_eq : ∀ w ∈ σ, (σ.erase w).image lam = (σ.image lam).erase (lam w) := by
        intro w hw
        ext z
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨u, ⟨huw, hu_mem⟩, rfl⟩
          exact ⟨fun h => huw (hinj hu_mem hw h), ⟨u, hu_mem, rfl⟩⟩
        · rintro ⟨hz, ⟨u, hu_mem, rfl⟩⟩
          exact ⟨u, ⟨fun h => hz (congrArg lam h), hu_mem⟩, rfl⟩
      have himg_eq : ((σ.image lam).filter (fun z => IsPosAlt k ((σ.image lam).erase z))) =
          (posAltFacets k lam σ).image lam := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_image, posAltFacets]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hpos_erase⟩
          refine ⟨w, ⟨hw, ?_⟩, rfl⟩
          rwa [herase_eq w hw]
        · rintro ⟨w, ⟨hw, hpos_erase⟩, rfl⟩
          rw [herase_eq w hw] at hpos_erase
          exact ⟨⟨w, hw, rfl⟩, hpos_erase⟩
      rw [himg_eq, Finset.card_image_of_injOn]
      exact hinj.mono (Finset.filter_subset _ _)
    rw [hfilter_card]
    exact odd_card_posAlt_erase_iff_finset (σ.image lam) himg hLnz hLnc
  · have hle : (σ.image lam).card ≤ k + 1 := by
      have := Finset.card_image_le (s := σ) (f := lam)
      omega
    have hrhs : ¬ (IsPosAlt (k + 1) (σ.image lam) ∨ IsNegAlt (k + 1) (σ.image lam)) := by
      rintro (h | h)
      · exact himg (card_eq_of_isAltWithSign (Or.inl rfl) h)
      · exact himg (card_eq_of_isAltWithSign (Or.inr rfl) h)
    have hlhs : ¬ Odd (posAltFacets k lam σ).card := by
      rcases (posAltFacets k lam σ).eq_empty_or_nonempty with hemp | ⟨w1, hw1⟩
      · simp [hemp]
      · simp only [posAltFacets, Finset.mem_filter] at hw1
        rcases hw1 with ⟨hw1_mem, hw1_pos⟩
        have hw1_card : ((σ.erase w1).image lam).card = k + 1 :=
          card_eq_of_isAltWithSign (Or.inl rfl) hw1_pos
        have herase1_eq : (σ.erase w1).image lam = σ.image lam := by
          apply Finset.eq_of_subset_of_card_le
          · exact Finset.image_subset_image (Finset.erase_subset w1 σ)
          · omega
        have hlam1_mem : lam w1 ∈ (σ.erase w1).image lam := by
          rw [herase1_eq]
          exact Finset.mem_image_of_mem lam hw1_mem
        rcases Finset.mem_image.mp hlam1_mem with ⟨w2, hw2_erase, hlam2⟩
        have hw2_ne : w2 ≠ w1 := (Finset.mem_erase.mp hw2_erase).1
        have hw2_mem : w2 ∈ σ := (Finset.mem_erase.mp hw2_erase).2
        have herase2_eq : (σ.erase w2).image lam = σ.image lam := by
          apply Finset.Subset.antisymm
          · exact Finset.image_subset_image (Finset.erase_subset w2 σ)
          · intro z hz
            rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
            by_cases hv2 : v = w2
            · subst hv2
              exact Finset.mem_image.mpr ⟨w1, Finset.mem_erase.mpr ⟨hw2_ne.symm, hw1_mem⟩, hlam2.symm⟩
            · exact Finset.mem_image_of_mem lam (Finset.mem_erase.mpr ⟨hv2, hv⟩)
        have hset : posAltFacets k lam σ = {w1, w2} := by
          ext w
          simp only [posAltFacets, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hw_mem, hw_pos⟩
            by_contra hnot
            push_neg at hnot
            have hw_card : ((σ.erase w).image lam).card = k + 1 :=
              card_eq_of_isAltWithSign (Or.inl rfl) hw_pos
            have herase_w1 : (σ.erase w).image lam = ((σ.erase w).erase w1).image lam := by
              ext z
              simp only [Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨v, ⟨hvw, hv_mem⟩, rfl⟩
                by_cases hv1 : v = w1
                · subst hv1
                  exact ⟨w2, ⟨hw2_ne, hnot.2.symm, hw2_mem⟩, hlam2⟩
                · exact ⟨v, ⟨hv1, hvw, hv_mem⟩, rfl⟩
              · rintro ⟨v, ⟨_, hvw, hv_mem⟩, rfl⟩
                exact ⟨v, ⟨hvw, hv_mem⟩, rfl⟩
            have hle_k : ((σ.erase w).image lam).card ≤ ((σ.erase w).erase w1).card := by
              rw [herase_w1]
              exact Finset.card_image_le
            have hcard_er : ((σ.erase w).erase w1).card = k := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hnot.1.symm, hw1_mem⟩),
                Finset.card_erase_of_mem hw_mem, hcard]
              omega
            omega
          · rintro (rfl | rfl)
            · exact ⟨hw1_mem, hw1_pos⟩
            · refine ⟨hw2_mem, ?_⟩
              rw [herase2_eq, ← herase1_eq]
              exact hw1_pos
        rw [hset, Finset.card_pair hw2_ne.symm]
        decide
    simp [hlhs, hrhs]

end Impl.Combinatorics.AlternatingParity
