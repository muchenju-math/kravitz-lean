import Kravitz.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Almost-periods of representation counts

Parseval bounds the size of the large spectrum. Placing the phases
on this spectrum into equal bins gives a common nonzero almost-period.
-/

open Finset Function
open scoped BigOperators

namespace Kravitz

noncomputable section

variable {p : ℕ}

section PhaseGrid
variable [NeZero p]

private def phase (x : ZMod p) : ℝ := x.val / (p : ℝ)

omit [NeZero p] in
private theorem phase_nonneg (x : ZMod p) : 0 ≤ phase x := by
  unfold phase
  positivity

private theorem phase_lt_one (x : ZMod p) : phase x < 1 := by
  unfold phase
  apply (div_lt_one (Nat.cast_pos.mpr (NeZero.pos p))).mpr
  exact_mod_cast ZMod.val_lt x

private def phaseBin (L : ℕ) (hL : 0 < L) (x : ZMod p) : Fin L :=
  ⟨⌊(L : ℝ) * phase x⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (phase_nonneg x))).mpr
    (by simpa only [mul_one] using
      mul_lt_mul_of_pos_left (phase_lt_one x) (Nat.cast_pos.mpr hL))⟩

private theorem phase_diff_le {L : ℕ} (hL : 0 < L) {x y : ZMod p}
    (h : phaseBin L hL x = phaseBin L hL y) :
    |phase x - phase y| ≤ 1 / (L : ℝ) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hx := Nat.floor_le (mul_nonneg hL'.le (phase_nonneg x))
  have hy := Nat.floor_le (mul_nonneg hL'.le (phase_nonneg y))
  have hx' := Nat.lt_floor_add_one ((L : ℝ) * phase x)
  have hy' := Nat.lt_floor_add_one ((L : ℝ) * phase y)
  have hf : ⌊(L : ℝ) * phase x⌋₊ = ⌊(L : ℝ) * phase y⌋₊ := congrArg Fin.val h
  rw [hf] at hx hx'
  apply (le_div_iff₀ hL').mpr
  rw [← abs_of_pos hL', ← abs_mul, sub_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem phase_character (x y : ZMod p) :
    character (x - y) = Complex.exp (Complex.I * ((2 * Real.pi * (phase x - phase y) : ℝ) : ℂ)) := by
  have he : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod p) = x - y := by simp
  rw [← he, ZMod.stdAddChar_coe]
  congr 1
  unfold phase
  push_cast
  ring

private theorem character_error (x y : ZMod p) :
    ‖character (x - y) - 1‖ ≤ 2 * Real.pi * |phase x - phase y| := by
  rw [phase_character]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private theorem spectrum_pigeonhole (Γ : Finset (ZMod p)) (L : ℕ) (hL : 0 < L)
    (hp : L ^ Γ.card < p) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ r ∈ Γ, ‖character (r * d) - 1‖ ≤ 2 * Real.pi / (L : ℝ) := by
  let box (x : ZMod p) (r : Γ) := phaseBin L hL (r.1 * x)
  have hnot : ¬ Injective box := by
    intro h
    have hcard := Fintype.card_le_of_injective box h
    simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
    exact (not_le_of_gt hp) hcard
  change ¬ ∀ ⦃x y : ZMod p⦄, box x = box y → x = y at hnot
  push Not at hnot
  obtain ⟨x, y, hxy, hne⟩ := hnot
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
  intro r hr
  have hb : phaseBin L hL (r * x) = phaseBin L hL (r * y) :=
    congrFun hxy (⟨r, hr⟩ : Γ)
  rw [mul_sub]
  calc
    _ ≤ 2 * Real.pi * |phase (r * x) - phase (r * y)| := character_error _ _
    _ ≤ 2 * Real.pi * (1 / (L : ℝ)) :=
      mul_le_mul_of_nonneg_left (phase_diff_le hL hb) (by positivity)
    _ = _ := by ring

end PhaseGrid

private theorem large_spectrum_card [Fact p.Prime] (hp : 2 < p) (A : Finset (ZMod p))
    (η : ℝ) (hη : 0 < η) :
    (univ.filter (fun r => η < ‖fourierCoeff A (-2 * r)‖)).card ≤ ⌈1 / η^2⌉₊ := by
  let Γ := univ.filter (fun r => η < ‖fourierCoeff A (-2 * r)‖)
  have hbij : Bijective (fun r : ZMod p => -2 * r) :=
    mulLeft_bijective₀ (-2) (neg_ne_zero.mpr (two_ne_zero_zmod hp))
  have hparseval : ∑ r : ZMod p, ‖fourierCoeff A (-2 * r)‖^2 ≤ 1 := by
    exact (hbij.sum_comp (fun r => ‖fourierCoeff A r‖^2)).le.trans (fourier_mass_le_one A)
  have hsum : (Γ.card : ℝ) * η^2 ≤ 1 := by
    calc
      _ = ∑ _r ∈ Γ, η^2 := by simp
      _ ≤ ∑ r ∈ Γ, ‖fourierCoeff A (-2 * r)‖^2 := by
        apply sum_le_sum
        intro r hr
        have h := (mem_filter.mp hr).2
        exact pow_le_pow_left₀ hη.le h.le 2
      _ ≤ ∑ r : ZMod p, ‖fourierCoeff A (-2 * r)‖^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ 1 := hparseval
  have hcard : (Γ.card : ℝ) ≤ 1 / η^2 := (le_div_iff₀ (by positivity)).mpr hsum
  change Γ.card ≤ _
  exact_mod_cast hcard.trans (Nat.le_ceil _)

section Bounds
variable [NeZero p]

private theorem norm_character_sub_one_le_two (t : ZMod p) : ‖character t - 1‖ ≤ 2 := by
  calc
    _ ≤ ‖character t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp; norm_num

private theorem difference_estimate (A : Finset (ZMod p)) (u d : ZMod p) {η β : ℝ}
    (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hchar : ∀ r : ZMod p, η < ‖fourierCoeff A (-2 * r)‖ → ‖character (r * d) - 1‖ ≤ β) :
    |representationCount A (u + d) - representationCount A u| ≤ 2 * η + β := by
  let f := fourierCoeff A
  let g (r : ZMod p) := (f r)^2 * f (-2 * r) * character (r * u) * (character (r * d) - 1)
  have hsum : ((representationCount A (u + d) - representationCount A u : ℝ) : ℂ) =
      ∑ r : ZMod p, g r := by
    push_cast
    rw [representation_fourier, representation_fourier, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    simp only [g, f, mul_add, AddChar.map_add_eq_mul]
    ring
  have hterm (r : ZMod p) : ‖g r‖ ≤ (2 * η + β) * ‖f r‖^2 := by
    simp only [g, norm_mul, norm_pow, character_norm, mul_one]
    have hw := sq_nonneg ‖f r‖
    have hnorm := norm_nonneg (character (r * d) - 1)
    rw [mul_assoc, mul_comm (2 * η + β)]
    apply mul_le_mul_of_nonneg_left _ hw
    by_cases h : η < ‖f (-2 * r)‖
    · have h₁ := fourierCoeff_norm_le_one A (-2 * r)
      have h₂ := hchar r h
      change ‖f (-2 * r)‖ ≤ 1 at h₁
      calc
        _ ≤ 1 * β := mul_le_mul h₁ h₂ hnorm zero_le_one
        _ ≤ _ := by linarith
    · have h₂ := norm_character_sub_one_le_two (r * d)
      calc
        _ ≤ η * 2 := mul_le_mul (le_of_not_gt h) h₂ hnorm hη
        _ ≤ _ := by linarith
  calc
    _ = ‖((representationCount A (u + d) - representationCount A u : ℝ) : ℂ)‖ :=
      Complex.norm_real _ |>.symm
    _ = ‖∑ r : ZMod p, g r‖ := by rw [hsum]
    _ ≤ ∑ r : ZMod p, ‖g r‖ := norm_sum_le _ _
    _ ≤ ∑ r : ZMod p, (2 * η + β) * ‖f r‖^2 := sum_le_sum fun r _ => hterm r
    _ = (2 * η + β) * ∑ r : ZMod p, ‖f r‖^2 := (mul_sum ..).symm
    _ ≤ _ := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (fourier_mass_le_one A) (by positivity : 0 ≤ 2 * η + β)

end Bounds

/-- Uniform nonzero almost-periods for all sufficiently large primes. -/
theorem almostPeriods (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ [Fact p.Prime], ∀ A : Finset (ZMod p),
      ∃ d : ZMod p, d ≠ 0 ∧ ∀ u : ZMod p,
        |representationCount A (u + d) - representationCount A u| < δ := by
  let η : ℝ := δ / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (max 1 (4 * Real.pi / δ))
  have hL' : (1 : ℝ) < L := (le_max_left _ _).trans_lt hL
  have hLpos : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
  have hβ : 2 * η + 2 * Real.pi / (L : ℝ) < δ := by
    have h := (le_max_right 1 (4 * Real.pi / δ)).trans_lt hL
    have h' := (div_lt_iff₀ hδ).mp h
    have h'' : 2 * Real.pi / (L : ℝ) < δ / 2 := by
      apply (div_lt_iff₀ (Nat.cast_pos.mpr hLpos)).mpr
      nlinarith
    dsimp [η]
    linarith
  refine ⟨max 3 (L ^ ⌈1 / η^2⌉₊ + 1), ?_⟩
  intro p hp inst A
  have hp₃ : 2 < p := (Nat.lt_succ_self 2).trans_le ((le_max_left _ _).trans hp)
  let Γ := univ.filter (fun r : ZMod p => η < ‖fourierCoeff A (-2 * r)‖)
  have hΓ := large_spectrum_card hp₃ A η hη
  have hpL : L ^ Γ.card < p :=
    (Nat.pow_le_pow_right hLpos hΓ).trans_lt <|
      (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans hp)
  obtain ⟨d, hd, hchar⟩ := spectrum_pigeonhole Γ L hLpos hpL
  refine ⟨d, hd, fun u => ?_⟩
  exact (difference_estimate A u d hη.le (by positivity)
    (fun r hr => hchar r (mem_filter.mpr ⟨mem_univ _, hr⟩))).trans_lt hβ

end

end Kravitz
