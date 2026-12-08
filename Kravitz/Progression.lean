import Kravitz.Basic
import Kravitz.Covering
import Mathlib.Algebra.Field.ZMod

/-!
# The progression obstruction

Thickening the prime grid gives a circle set to which the covering
lemma applies. A grid point within distance `2 / p` of the center
must be the center or one of its two neighbors.
-/

open Finset Set Metric MeasureTheory
open scoped Pointwise

namespace Kravitz

noncomputable section

variable {p : ℕ} [NeZero p]

private abbrev grid : ZMod p →+ UnitAddCircle := ZMod.toAddCircle

private def thicken (A : Finset (ZMod p)) (r : ℝ) : Set UnitAddCircle :=
  ⋃ j ∈ A, closedBall (grid j) r

private theorem measure_thicken (A : Finset (ZMod p)) {r : ℝ} (hr : 0 ≤ r)
    (hsep : 2 * r < 1 / (p : ℝ)) :
    circleMeasure (thicken A r) = A.card * (2 * r) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (NeZero.pos p)
  have hr' : r ≤ 1 / 2 := by
    have h := (div_le_iff₀ hp).mpr (show (1 : ℝ) ≤ 1 * p by simpa only [one_mul])
    linarith
  have hd : (A : Set (ZMod p)).PairwiseDisjoint (fun j => closedBall (grid j) r) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hdist := grid_separated hij
    have htri := dist_triangle (grid i) x (grid j)
    rw [dist_comm (grid i) x] at htri
    have hx' := mem_closedBall.mp hx
    have hy' := mem_closedBall.mp hy
    linarith
  calc
    _ = ∑ j ∈ A, circleMeasure (closedBall (grid j) r) :=
      measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
    _ = _ := by simp [circleMeasure_closedBall _ _ hr hr']

private theorem arc_subset_thicken {A : Finset (ZMod p)} {a : ZMod p} (ha : a ∈ A) (r : ℝ) :
    closedArc (a.val / (p : ℝ) - r) (a.val / (p : ℝ) + r) ⊆ thicken A r := by
  rintro _ ⟨x, hx, rfl⟩
  apply mem_iUnion₂.mpr
  refine ⟨a, ha, ?_⟩
  rw [mem_closedBall, dist_eq_norm, ZMod.toAddCircle_apply, ← AddCircle.coe_sub]
  have hnorm :
      ‖((x - a.val / (p : ℝ) : ℝ) : UnitAddCircle)‖ ≤ |x - a.val / (p : ℝ)| :=
    QuotientAddGroup.norm_mk_le_norm
  exact hnorm.trans (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)

private theorem norm_thickened_representation {A : Finset (ZMod p)} {r : ℝ} {v : ZMod p}
    (hv : grid v ∈ thicken A r + thicken A r - circleDouble '' thicken A r) :
    ∃ z ∈ sumset A, ‖grid (v - z)‖ ≤ 4 * r := by
  obtain ⟨_, hsum, _, ⟨z, hz, rfl⟩, hv⟩ := Set.mem_sub.mp hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hsum
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
  obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp hy
  obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.mp hz
  refine ⟨a + b - 2 * c, mem_sumset.mpr ⟨a, ha, b, hb, c, hc, rfl⟩, ?_⟩
  change dist x (grid a) ≤ r at hxa
  change dist y (grid b) ≤ r at hyb
  change dist z (grid c) ≤ r at hzc
  rw [dist_eq_norm] at hxa hyb hzc
  rw [map_sub, map_sub, map_add, show 2 * c = (2 : ℕ) • c by simp [two_mul],
    map_nsmul, ← hv, circleDouble_apply]
  have he : x + y - 2 • z - (grid a + grid b - 2 • grid c) =
      (x - grid a) + (y - grid b) - ((z - grid c) + (z - grid c)) := by abel
  rw [he]
  have h1 := norm_sub_le ((x - grid a) + (y - grid b)) ((z - grid c) + (z - grid c))
  have h2 := norm_add_le (x - grid a) (y - grid b)
  have h3 := norm_add_le (z - grid c) (z - grid c)
  linarith

private theorem adjacent_hit (A : Finset (ZMod p)) (hA : (p : ℝ) / 4 < A.card) (v : ZMod p) :
    v - 1 ∈ sumset A ∨ v ∈ sumset A ∨ v + 1 ∈ sumset A := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let C : ℝ := A.card
  have hC : 0 < C := by dsimp only [C]; linarith
  obtain ⟨r, hrlo, hrhi⟩ := exists_between (show 1 / (8 * C) < 1 / (2 * (p : ℝ)) by
    apply one_div_lt_one_div_of_lt (by positivity)
    dsimp only [C]
    linarith)
  have hr : 0 < r := lt_trans (by positivity) hrlo
  have hsep : 2 * r < 1 / (p : ℝ) := by
    rw [show (1 : ℝ) / p = 2 * (1 / (2 * p)) by ring]
    linarith
  have hK : IsCompact (thicken A r) := A.isCompact_biUnion fun j _ => isCompact_closedBall (grid j) r
  have hm : 1 / 4 < circleMeasure (thicken A r) := by
    rw [measure_thicken A hr.le hsep]
    have h := (div_lt_iff₀ (show 0 < 8 * C by positivity)).mp hrlo
    change 1 / 4 < C * (2 * r)
    nlinarith
  have hAne : A.Nonempty := Finset.card_pos.mp (by dsimp only [C] at hC; exact_mod_cast hC)
  obtain ⟨a, ha⟩ := hAne
  have hcover := circleCovering_of_arc hK hm
    (show a.val / (p : ℝ) - r < a.val / (p : ℝ) + r by linarith)
    (arc_subset_thicken ha r)
  have hv : grid v ∈ thicken A r + thicken A r - circleDouble '' thicken A r := by
    rw [hcover]
    trivial
  obtain ⟨z, hz, hnorm⟩ := norm_thickened_representation hv
  have hlt : ‖grid (v - z)‖ < 2 / (p : ℝ) := by
    rw [show (2 : ℝ) / p = 2 * (1 / p) by ring]
    linarith
  rcases grid_norm_lt_two hlt with h | h | h
  · exact Or.inr (Or.inl (sub_eq_zero.mp h ▸ hz))
  · exact Or.inl (show v - 1 ∈ sumset A by
      have he : v - 1 = z := by rw [← h]; abel
      exact he.symm ▸ hz)
  · exact Or.inr (Or.inr (show v + 1 ∈ sumset A by
      have he : v + 1 = z := by rw [← neg_neg (1 : ZMod p), ← h]; abel
      exact he.symm ▸ hz))

omit [NeZero p] in
private theorem scale_back [Fact p.Prime] (A : Finset (ZMod p)) {d v : ZMod p} (hd : d ≠ 0)
    (h : v ∈ sumset (A.image fun x => d⁻¹ * x)) : d * v ∈ sumset A := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := mem_sumset.mp h
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
  refine mem_sumset.mpr ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, ?_⟩
  calc
    _ = (d * d⁻¹) * (a₀ + b₀ - 2 * c₀) := by rw [mul_inv_cancel₀ hd, one_mul]
    _ = _ := by ring

omit [NeZero p] in
/-- Above density `1/4`, the complement of the sumset contains no nonconstant 3-AP. -/
theorem noMissingProgression [Fact p.Prime] (A : Finset (ZMod p)) (hA : (p : ℝ) / 4 < A.card)
    {u d : ZMod p} (hd : d ≠ 0) :
    u - d ∈ sumset A ∨ u ∈ sumset A ∨ u + d ∈ sumset A := by
  let B := A.image fun x => d⁻¹ * x
  let v := d⁻¹ * u
  have hB : B.card = A.card :=
    card_image_of_injOn (mul_right_injective₀ (inv_ne_zero hd)).injOn
  have hv := adjacent_hit B (hB ▸ hA) v
  have he : d * v = u := by rw [show d * v = (d * d⁻¹) * u by dsimp [v]; ring,
    mul_inv_cancel₀ hd, one_mul]
  rcases hv with hv | hv | hv
  · exact Or.inl (by simpa only [mul_sub, he, mul_one] using scale_back A hd hv)
  · exact Or.inr (Or.inl (by simpa only [he] using scale_back A hd hv))
  · exact Or.inr (Or.inr (by simpa only [mul_add, he, mul_one] using scale_back A hd hv))

end

end Kravitz
