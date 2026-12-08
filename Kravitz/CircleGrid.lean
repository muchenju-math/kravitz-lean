import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

/-!
# Haar measure and grids on the circle

We deduce the compact-set case of Kemperman's inequality on the
unit circle from Cauchy–Davenport on successively finer prime grids.
-/

open MeasureTheory Metric Set Filter
open scoped Pointwise Topology

namespace Kravitz

noncomputable section

/-- Normalized Haar measure on the unit circle. -/
abbrev circleMeasure (X : Set UnitAddCircle) : ℝ :=
  (volume : Measure UnitAddCircle).real X

@[simp] theorem circleMeasure_univ : circleMeasure univ = 1 := by
  simp [measureReal_def]

theorem circleMeasure_mono {X Y : Set UnitAddCircle} (h : X ⊆ Y) :
    circleMeasure X ≤ circleMeasure Y :=
  measureReal_mono h

theorem circleMeasure_closedBall (x : UnitAddCircle) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    circleMeasure (closedBall x r) = 2 * r := by
  simp [measureReal_def, AddCircle.volume_closedBall, min_eq_right (show 2 * r ≤ 1 by linarith),
    hr]

theorem circleMeasure_ball (x : UnitAddCircle) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    circleMeasure (ball x r) = 2 * r :=
  (measureReal_congr AddCircle.closedBall_ae_eq_ball).symm.trans
    (circleMeasure_closedBall x r hr hr')

section Grid
variable {p : ℕ} [NeZero p]

private theorem grid_size_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)

theorem grid_norm (x : ZMod p) :
    ‖ZMod.toAddCircle x‖ = (min x.val (p - x.val) : ℕ) / (p : ℝ) := by
  rw [ZMod.toAddCircle_apply]
  simpa [Nat.mod_eq_of_lt (ZMod.val_lt x)] using
    (AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := x.val) (n := p))

theorem grid_separated {x y : ZMod p} (hxy : x ≠ y) :
    1 / (p : ℝ) ≤ dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) := by
  rw [dist_eq_norm, ← map_sub, grid_norm, div_le_div_iff_of_pos_right (grid_size_pos (p := p))]
  have hz : (x - y).val ≠ 0 := fun hz => hxy (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz))
  have hlt := ZMod.val_lt (x - y)
  exact_mod_cast (show (1 : ℕ) ≤ min (x - y).val (p - (x - y).val) by omega)

theorem grid_close (x : UnitAddCircle) :
    ∃ j : ZMod p, dist x (ZMod.toAddCircle j) ≤ 1 / (2 * (p : ℝ)) := by
  obtain ⟨x⟩ := x
  change ∃ j : ZMod p, dist (x : UnitAddCircle) (ZMod.toAddCircle j) ≤ _
  let j : ℤ := round ((p : ℝ) * x)
  refine ⟨(j : ZMod p), ?_⟩
  rw [ZMod.toAddCircle_intCast, dist_eq_norm, ← AddCircle.coe_sub]
  have hnorm :
      ‖((x - (j : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle)‖ ≤ |x - (j : ℝ) / (p : ℝ)| :=
    QuotientAddGroup.norm_mk_le_norm
  refine hnorm.trans ?_
  have hp := grid_size_pos (p := p)
  rw [show x - (j : ℝ) / (p : ℝ) = ((p : ℝ) * x - (j : ℝ)) / (p : ℝ) by field_simp,
    abs_div, abs_of_pos hp, show (1 : ℝ) / (2 * p) = (1 / 2 : ℝ) / p by ring,
    div_le_div_iff_of_pos_right hp]
  exact abs_sub_round ((p : ℝ) * x)

theorem grid_norm_lt_two {x : ZMod p} (hx : ‖ZMod.toAddCircle x‖ < 2 / (p : ℝ)) :
    x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [grid_norm, div_lt_div_iff_of_pos_right (grid_size_pos (p := p))] at hx
  have hx' : min x.val (p - x.val) < 2 := by exact_mod_cast hx
  have hval := ZMod.val_lt x
  have h : x.val = 0 ∨ x.val = 1 ∨ x.val + 1 = p := by omega
  rcases h with h | h | h
  · exact Or.inl ((ZMod.val_eq_zero _).mp h)
  · right; left
    simpa [h] using (ZMod.natCast_zmod_val x).symm
  · right; right
    have hzero : x + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val x, ← Nat.cast_one,
        ← Nat.cast_add, h, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hzero

theorem gridBall_pairwise {A : Finset (ZMod p)} (r : ℝ) (hr : 2 * r ≤ 1 / (p : ℝ)) :
    (A : Set (ZMod p)).PairwiseDisjoint (fun j => ball (ZMod.toAddCircle j) r) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hdist := grid_separated hij
  have htri := dist_triangle (ZMod.toAddCircle i) x (ZMod.toAddCircle j)
  rw [dist_comm _ x] at htri
  have hi' := mem_ball.mp hxi
  have hj' := mem_ball.mp hxj
  linarith

theorem circleMeasure_gridBalls (A : Finset (ZMod p)) {r : ℝ} (hr : 0 ≤ r)
    (hr' : 2 * r ≤ 1 / (p : ℝ)) :
    circleMeasure (⋃ j ∈ A, ball (ZMod.toAddCircle j) r) = A.card * (2 * r) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (NeZero.pos p)
  have h1 : (1 : ℝ) / p ≤ 1 := (div_le_iff₀ (grid_size_pos (p := p))).2 (by simpa only [one_mul] using hp)
  have hhalf : r ≤ 1 / 2 := by linarith
  calc
    _ = ∑ j ∈ A, circleMeasure (ball (ZMod.toAddCircle j) r) :=
      measureReal_biUnion_finset (gridBall_pairwise (A := A) r hr')
        (fun _ _ => measurableSet_ball)
    _ = _ := by simp [circleMeasure_ball _ _ hr hhalf]

private def gridCover (X : Set UnitAddCircle) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun j =>
    ∃ x ∈ X, dist x (ZMod.toAddCircle j) ≤ 1 / (2 * (p : ℝ))

private theorem mem_gridCover {X : Set UnitAddCircle} {j : ZMod p} :
    j ∈ gridCover X ↔ ∃ x ∈ X, dist x (ZMod.toAddCircle j) ≤ 1 / (2 * (p : ℝ)) := by
  classical
  simp [gridCover]

private theorem gridCover_nonempty {X : Set UnitAddCircle} (hX : X.Nonempty) :
    (gridCover (p := p) X).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨j, hj⟩ := grid_close (p := p) x
  exact ⟨j, mem_gridCover.mpr ⟨x, hx, hj⟩⟩

private theorem measure_le_gridCover (X : Set UnitAddCircle) :
    circleMeasure X ≤ (gridCover (p := p) X).card / (p : ℝ) := by
  let r : ℝ := 1 / (2 * (p : ℝ))
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (NeZero.pos p)
  have hhalf : r ≤ 1 / 2 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hdouble : 2 * r = 1 / (p : ℝ) := by dsimp [r]; ring
  calc
    circleMeasure X ≤ circleMeasure (⋃ j ∈ gridCover (p := p) X,
        closedBall (ZMod.toAddCircle j) r) := by
      apply circleMeasure_mono
      intro x hx
      obtain ⟨j, hj⟩ := grid_close (p := p) x
      exact mem_iUnion₂.mpr ⟨j, mem_gridCover.mpr ⟨x, hx, hj⟩, hj⟩
    _ ≤ ∑ j ∈ gridCover (p := p) X, circleMeasure (closedBall (ZMod.toAddCircle j) r) :=
      measureReal_biUnion_finset_le _ _
    _ = _ := by
      simp_rw [circleMeasure_closedBall _ _ (by dsimp [r]; positivity) hhalf, hdouble]
      simp [div_eq_mul_inv]

private theorem grid_sum_measure (hp : p.Prime) {X Y : Set UnitAddCircle}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    min 1 (circleMeasure X + circleMeasure Y - 1 / (p : ℝ)) ≤
      circleMeasure (cthickening (2 / (p : ℝ)) (X + Y)) := by
  let A := gridCover (p := p) X
  let B := gridCover (p := p) Y
  let r : ℝ := 1 / (2 * (p : ℝ))
  have hr : 2 * r = 1 / (p : ℝ) := by dsimp [r]; ring
  have ha : A.Nonempty := gridCover_nonempty hX
  have hb : B.Nonempty := gridCover_nonempty hY
  have hsum : (⋃ j ∈ A + B, ball (ZMod.toAddCircle j) r) ⊆
      cthickening (2 / (p : ℝ)) (X + Y) := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hj
    obtain ⟨u, hu, hua⟩ := mem_gridCover.mp ha
    obtain ⟨v, hv, hvb⟩ := mem_gridCover.mp hb
    refine mem_cthickening_of_dist_le x (u + v) _ _ (Set.add_mem_add hu hv) ?_
    have hdist := dist_add_add_le (ZMod.toAddCircle a) (ZMod.toAddCircle b) u v
    rw [dist_comm (ZMod.toAddCircle a) u, dist_comm (ZMod.toAddCircle b) v] at hdist
    have htri := dist_triangle x (ZMod.toAddCircle (a + b)) (u + v)
    rw [map_add] at htri
    change dist x (ZMod.toAddCircle (a + b)) < r at hxj
    rw [map_add] at hxj
    change dist u (ZMod.toAddCircle a) ≤ r at hua
    change dist v (ZMod.toAddCircle b) ≤ r at hvb
    have h4 : 2 / (p : ℝ) = 4 * r := by dsimp [r]; ring
    linarith [show 0 ≤ r by dsimp [r]; positivity]
  have hCD := ZMod.cauchy_davenport hp ha hb
  have hc : 1 ≤ A.card + B.card := by
    have := Finset.card_pos.mpr ha
    omega
  have hcast : min (p : ℝ) ((A.card : ℝ) + B.card - 1) ≤ ((A + B).card : ℝ) := by
    exact_mod_cast hCD
  have hpR := grid_size_pos (p := p)
  calc
    _ ≤ min 1 ((A.card : ℝ) / p + B.card / p - 1 / p) :=
      min_le_min le_rfl (by linarith [measure_le_gridCover (p := p) X,
        measure_le_gridCover (p := p) Y])
    _ = min (p : ℝ) ((A.card : ℝ) + B.card - 1) / p := by
      rw [← min_div_div_right hpR.le, div_self hpR.ne', sub_div, add_div]
    _ ≤ ((A + B).card : ℝ) / p := div_le_div_of_nonneg_right hcast hpR.le
    _ = circleMeasure (⋃ j ∈ A + B, ball (ZMod.toAddCircle j) r) := by
      rw [circleMeasure_gridBalls _ (by dsimp [r]; positivity) hr.le, hr]
      ring
    _ ≤ _ := circleMeasure_mono hsum

end Grid

/-- The circle sumset inequality for nonempty compact summands. -/
theorem circle_sumset_inequality {X Y : Set UnitAddCircle}
    (hX : IsCompact X) (hY : IsCompact Y) (hneX : X.Nonempty) (hneY : Y.Nonempty) :
    min 1 (circleMeasure X + circleMeasure Y) ≤ circleMeasure (X + Y) := by
  have ht : Tendsto (fun r => circleMeasure (cthickening r (X + Y))) (𝓝 0)
      (𝓝 (circleMeasure (X + Y))) := by
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
      (tendsto_measure_cthickening_of_isCompact (hX.add hY))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨γ, hγ, hnear⟩ := Metric.tendsto_nhds_nhds.mp ht (ε / 2) (by positivity)
  let η := min γ ε
  have hη : 0 < η := lt_min hγ hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / η)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes n
  have inst : NeZero p := ⟨hprime.ne_zero⟩
  have hgt : 2 / η < (p : ℝ) := hn.trans_le (Nat.cast_le.mpr hp)
  have hpR := grid_size_pos (p := p)
  have hsm : 2 / (p : ℝ) < η := (div_lt_iff₀ hpR).mpr <| by
    have := (div_lt_iff₀ hη).mp hgt
    linarith
  have hrad : dist (2 / (p : ℝ)) 0 < γ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hsm.trans_le (min_le_left _ _)
  have hdiff := hnear hrad
  rw [Real.dist_eq] at hdiff
  have hmeasure := (abs_lt.mp hdiff).2
  have hpε : 1 / (p : ℝ) < ε / 2 := by
    have h := hsm.trans_le (min_le_right γ ε)
    rw [show (2 : ℝ) / p = 2 * (1 / p) by ring] at h
    linarith
  have hquant := grid_sum_measure hprime hneX hneY
  have hmin : min 1 (circleMeasure X + circleMeasure Y) - 1 / (p : ℝ) ≤
      min 1 (circleMeasure X + circleMeasure Y - 1 / (p : ℝ)) :=
    le_min (by linarith [min_le_left (1 : ℝ) (circleMeasure X + circleMeasure Y),
      show 0 ≤ 1 / (p : ℝ) by positivity]) (by
        have h := min_le_right (1 : ℝ) (circleMeasure X + circleMeasure Y)
        linarith)
  linarith

end

end Kravitz
