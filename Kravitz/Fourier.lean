import Kravitz.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# Fourier expansion and Parseval

The character is Mathlib's standard additive character of `ZMod p`.
We normalize the Fourier transform by `1/p`.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace Kravitz

noncomputable section

variable {p : ℕ} [NeZero p]

abbrev character : AddChar (ZMod p) ℂ := ZMod.stdAddChar

@[simp] theorem character_norm (t : ZMod p) : ‖character t‖ = 1 := by
  exact Circle.norm_coe _

private theorem character_conj (t : ZMod p) : conj (character t) = character (-t) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (character_norm t)).symm

private theorem orthogonality (t : ZMod p) :
    ∑ r : ZMod p, character (r * t) = if t = 0 then (p : ℂ) else 0 := by
  simpa only [ZMod.card, apply_ite, Nat.cast_zero] using
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p)

private def rawFourier (A : Finset (ZMod p)) (r : ZMod p) : ℂ :=
  ∑ a ∈ A, character (-r * a)

/-- The normalized Fourier coefficient of the indicator function of `A`. -/
def fourierCoeff (A : Finset (ZMod p)) (r : ZMod p) : ℂ :=
  rawFourier A r / (p : ℂ)

theorem fourierCoeff_norm_le_one (A : Finset (ZMod p)) (r : ZMod p) :
    ‖fourierCoeff A r‖ ≤ 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rw [fourierCoeff, norm_div, Complex.norm_natCast, div_le_iff₀ hp, one_mul]
  calc
    _ ≤ ∑ a ∈ A, ‖character (-r * a)‖ := norm_sum_le _ _
    _ = A.card := by simp
    _ ≤ p := by exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card p)

private theorem raw_parseval (A : Finset (ZMod p)) :
    ∑ r : ZMod p, ‖rawFourier A r‖^2 = (p : ℝ) * A.card := by
  apply Complex.ofReal_injective
  push_cast
  calc
    ∑ r : ZMod p, ((‖rawFourier A r‖ : ℂ)^2) =
        ∑ r : ZMod p, ∑ a ∈ A, ∑ b ∈ A, character (r * (b - a)) := by
      apply sum_congr rfl
      intro r _
      rw [← Complex.mul_conj']
      simp only [rawFourier, map_sum, character_conj, sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ r : ZMod p, character (r * (b - a)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = _ := by
      simp_rw [orthogonality, sub_eq_zero, eq_comm (a := _)]
      simp [mul_comm]

/-- Parseval for the indicator of `A`. -/
theorem fourier_parseval (A : Finset (ZMod p)) :
    ∑ r : ZMod p, ‖fourierCoeff A r‖^2 = (A.card : ℝ) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [fourierCoeff, norm_div, Complex.norm_natCast, div_pow, ← sum_div, raw_parseval]
  field_simp

theorem fourier_mass_le_one (A : Finset (ZMod p)) :
    ∑ r : ZMod p, ‖fourierCoeff A r‖^2 ≤ 1 := by
  rw [fourier_parseval, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos p)), one_mul]
  exact_mod_cast (card_le_univ A).trans_eq (ZMod.card p)

private theorem raw_triple_product (A : Finset (ZMod p)) (r : ZMod p) :
    (rawFourier A r)^2 * rawFourier A (-2 * r) =
      ∑ t ∈ A ×ˢ (A ×ˢ A), character (-r * (t.1 + t.2.1 - 2 * t.2.2)) := by
  have hr : rawFourier A r = ∑ a ∈ A, character (-r * a) := rfl
  rw [pow_two, hr, sum_mul, sum_mul, sum_product]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, sum_mul, sum_product]
  apply sum_congr rfl
  intro b _
  rw [rawFourier, mul_sum]
  apply sum_congr rfl
  intro c _
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem raw_inversion (A : Finset (ZMod p)) (u : ZMod p) :
    ∑ r : ZMod p, (rawFourier A r)^2 * rawFourier A (-2 * r) * character (r * u) =
      (p : ℂ) * (representations A u).card := by
  have hterm (r : ZMod p) (t : ZMod p × ZMod p × ZMod p) :
      character (-r * (t.1 + t.2.1 - 2 * t.2.2)) * character (r * u) =
        character (r * (u - (t.1 + t.2.1 - 2 * t.2.2))) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc
    _ = ∑ r : ZMod p, ∑ t ∈ A ×ˢ (A ×ˢ A),
        character (r * (u - (t.1 + t.2.1 - 2 * t.2.2))) := by
      simp_rw [raw_triple_product, sum_mul, hterm]
    _ = ∑ t ∈ A ×ˢ (A ×ˢ A), ∑ r : ZMod p,
        character (r * (u - (t.1 + t.2.1 - 2 * t.2.2))) := sum_comm
    _ = ∑ _t ∈ representations A u, (p : ℂ) := by
      rw [representations, sum_filter]
      apply sum_congr rfl
      intro t _
      simp only [orthogonality, sub_eq_zero, eq_comm (a := u)]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- The Fourier expansion of the normalized representation count. -/
theorem representation_fourier (A : Finset (ZMod p)) (u : ZMod p) :
    (representationCount A u : ℂ) =
      ∑ r : ZMod p, (fourierCoeff A r)^2 * fourierCoeff A (-2 * r) * character (r * u) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hterm (r : ZMod p) :
      (fourierCoeff A r)^2 * fourierCoeff A (-2 * r) * character (r * u) =
        ((rawFourier A r)^2 * rawFourier A (-2 * r) * character (r * u)) / (p : ℂ)^3 := by
    unfold fourierCoeff
    ring
  simp_rw [hterm, ← sum_div, raw_inversion, representationCount]
  push_cast
  field_simp

omit [NeZero p] in
theorem two_ne_zero_zmod (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)

end

end Kravitz
