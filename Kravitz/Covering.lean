import Kravitz.CircleGrid
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The circle covering lemma

The proof keeps the combined measure of two summands above one half
while repeatedly doubling the common ambient set.
-/

open MeasureTheory Set Function Metric
open scoped Pointwise

namespace Kravitz

noncomputable section

/-- Doubling on `ℝ / ℤ`. -/
def circleDouble : UnitAddCircle →+ UnitAddCircle where
  toFun x := 2 • x
  map_zero' := nsmul_zero _
  map_add' x y := nsmul_add x y 2

local notation "D" => circleDouble

@[simp] theorem circleDouble_apply (x : UnitAddCircle) : D x = 2 • x := rfl

@[fun_prop] theorem continuous_circleDouble : Continuous D := by
  change Continuous (fun x : UnitAddCircle => 2 • x)
  fun_prop

private theorem double_surjective : Surjective D := by
  rintro ⟨x⟩
  refine ⟨(x / 2 : ℝ), ?_⟩
  rw [circleDouble_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  exact congrArg ((↑) : ℝ → UnitAddCircle) (by push_cast; ring)

private theorem double_preserving : MeasurePreserving D volume volume :=
  AddMonoidHom.measurePreserving continuous_circleDouble double_surjective rfl

/-- The nonzero element in the kernel of circle doubling. -/
private def halfTurn : UnitAddCircle := ZMod.toAddCircle (1 : ZMod 2)

private theorem double_halfTurn : D halfTurn = 0 := by
  rw [circleDouble_apply, halfTurn, ← map_nsmul]
  have h : 2 • (1 : ZMod 2) = 0 := by decide
  rw [h, map_zero]

private theorem double_eq_zero {x : UnitAddCircle} (hx : D x = 0) : x = 0 ∨ x = halfTurn := by
  obtain ⟨x⟩ := x
  change D (x : UnitAddCircle) = 0 at hx
  rw [circleDouble_apply, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨k : ℤ, hk⟩ := hx
  have hval : x = (k : ℝ) / 2 := by
    rw [zsmul_eq_mul, nsmul_eq_mul] at hk
    norm_num at hk
    linarith
  change (x : UnitAddCircle) = 0 ∨ (x : UnitAddCircle) = halfTurn
  have hcast : ZMod.toAddCircle (k : ZMod 2) = (((k : ℝ) / 2 : ℝ) : UnitAddCircle) := by
    simpa only [Nat.cast_ofNat] using (ZMod.toAddCircle_intCast (N := 2) k)
  rw [hval, ← hcast]
  have hlt := ZMod.val_lt (k : ZMod 2)
  have hcases : (k : ZMod 2).val = 0 ∨ (k : ZMod 2).val = 1 := by omega
  rcases hcases with h | h
  · simp [(ZMod.val_eq_zero _).mp h]
  · have he : (k : ZMod 2) = 1 := by
      simpa [h] using (ZMod.natCast_zmod_val (k : ZMod 2)).symm
    exact Or.inr (by simp [he, halfTurn])

private theorem double_fiber {x y : UnitAddCircle} (h : D x = D y) :
    x = y ∨ x = y + halfTurn := by
  have hz : D (x - y) = 0 := by rw [map_sub, h, sub_self]
  rcases double_eq_zero hz with hz | hz
  · exact Or.inl (sub_eq_zero.mp hz)
  · exact Or.inr (by rw [sub_eq_iff_eq_add] at hz; simpa [add_comm] using hz)

private def translate (t : UnitAddCircle) (X : Set UnitAddCircle) :=
  (fun x => t + x) '' X

private theorem compact_translate {X : Set UnitAddCircle} (hX : IsCompact X) (t : UnitAddCircle) :
    IsCompact (translate t X) :=
  hX.image (continuous_const.add continuous_id)

private theorem measure_translate (t : UnitAddCircle) {X : Set UnitAddCircle}
    (hX : MeasurableSet X) : circleMeasure (translate t X) = circleMeasure X := by
  have he : translate t X = (fun x => -t + x) ⁻¹' X := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [add_assoc] using hy
    · intro hx
      exact ⟨-t + x, hx, by simp [← add_assoc]⟩
  rw [he]
  exact congrArg ENNReal.toReal ((measurePreserving_add_left volume (-t)).measure_preimage hX.nullMeasurableSet)

private theorem measure_double_preimage {X : Set UnitAddCircle} (hX : MeasurableSet X) :
    circleMeasure (D ⁻¹' X) = circleMeasure X := by
  exact congrArg ENNReal.toReal (double_preserving.measure_preimage hX.nullMeasurableSet)

private def minusFiber (X : Set UnitAddCircle) :=
  D '' (X ∩ translate halfTurn X)

private theorem preimage_plus (X : Set UnitAddCircle) :
    D ⁻¹' (D '' X) = X ∪ translate halfTurn X := by
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    rcases double_fiber h.symm with h | h
    · exact Or.inl (h.symm ▸ hy)
    · exact Or.inr ⟨y, hy, by simpa [add_comm] using h.symm⟩
  · rintro (hx | ⟨y, hy, rfl⟩)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, by simp only [map_add, double_halfTurn, zero_add]⟩

private theorem preimage_minus (X : Set UnitAddCircle) :
    D ⁻¹' minusFiber X = X ∩ translate halfTurn X := by
  have hh : halfTurn + halfTurn = 0 := by simpa only [circleDouble_apply, two_nsmul] using
    double_halfTurn
  ext x
  constructor
  · rintro ⟨y, ⟨hy, z, hz, hzy⟩, hyx⟩
    rcases double_fiber hyx.symm with h | h
    · subst x
      exact ⟨hy, ⟨z, hz, hzy⟩⟩
    · refine ⟨?_, ⟨y, hy, by simpa [add_comm] using h.symm⟩⟩
      change halfTurn + z = y at hzy
      rw [h, ← hzy, add_comm halfTurn z, add_assoc, hh, add_zero]
      exact hz
  · exact fun hx => ⟨x, hx, rfl⟩

private theorem compact_minus {X : Set UnitAddCircle} (hX : IsCompact X) :
    IsCompact (minusFiber X) :=
  (hX.inter (compact_translate hX halfTurn)).image continuous_circleDouble

private theorem circleMeasure_fibers {X : Set UnitAddCircle} (hX : IsCompact X) :
    circleMeasure (D '' X) + circleMeasure (minusFiber X) = 2 * circleMeasure X := by
  rw [← measure_double_preimage (hX.image continuous_circleDouble).isClosed.measurableSet,
    ← measure_double_preimage (compact_minus hX).isClosed.measurableSet,
    preimage_plus, preimage_minus]
  rw [measureReal_union_add_inter (compact_translate hX halfTurn).isClosed.measurableSet]
  change circleMeasure X + circleMeasure (translate halfTurn X) = _
  rw [measure_translate _ hX.isClosed.measurableSet]
  ring

/-- The disjointness and measure conditions maintained by one doubling step. -/
private structure CoverState (C : Set UnitAddCircle) (t : UnitAddCircle)
    (E F : Set UnitAddCircle) : Prop where
  compactC : IsCompact C
  compactE : IsCompact E
  compactF : IsCompact F
  subE : E ⊆ C
  subF : F ⊆ C
  posE : 0 < circleMeasure E
  posF : 0 < circleMeasure F
  large : 1 / 2 < circleMeasure E + circleMeasure F
  disjoint : Disjoint (E + F) (translate t (D '' C))

private theorem small_doubled {C E F : Set UnitAddCircle} {t : UnitAddCircle}
    (hs : CoverState C t E F) : circleMeasure (D '' C) < 1 / 2 := by
  have hc : IsCompact (D '' C) := hs.compactC.image continuous_circleDouble
  have hpos : 0 < circleMeasure (D '' C) := by
    calc
      0 < circleMeasure E := hs.posE
      _ ≤ circleMeasure (D ⁻¹' (D '' C)) :=
        circleMeasure_mono (fun x hx => mem_image_of_mem D (hs.subE hx))
      _ = _ := measure_double_preimage hc.isClosed.measurableSet
  have hnonempty {A : Set UnitAddCircle} (hA : 0 < circleMeasure A) : A.Nonempty := by
    by_contra! he
    simp [he, measureReal_def] at hA
  have h₁ := circle_sumset_inequality hs.compactE hs.compactF
    (hnonempty hs.posE) (hnonempty hs.posF)
  have h₂ : circleMeasure (E + F) + circleMeasure (D '' C) ≤ 1 := by
    rw [← measure_translate t hc.isClosed.measurableSet,
      ← measureReal_union hs.disjoint (compact_translate hc t).isClosed.measurableSet]
    exact (circleMeasure_mono (subset_univ _)).trans_eq circleMeasure_univ
  have hlarge := hs.large
  rcases le_total (circleMeasure E + circleMeasure F) 1 with h | h
  · rw [min_eq_right h] at h₁
    linarith
  · rw [min_eq_left h] at h₁
    linarith

private theorem minus_plus_disjoint {C E F : Set UnitAddCircle} {t : UnitAddCircle}
    (hd : Disjoint (E + F) (translate t (D '' C))) :
    Disjoint (minusFiber E + D '' F) (translate (D t) (D '' (D '' C))) := by
  refine Set.disjoint_left.mpr ?_
  intro y hy hy'
  obtain ⟨a, ha, b, ⟨f, hf, rfl⟩, hab⟩ := Set.mem_add.mp hy
  obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hy'
  change a + D f = D t + D c at hab
  let z := t + c
  have he : D (z - f) = a := by
    rw [map_sub, show D z = D t + D c by exact map_add _ _ _, ← hab]
    abel
  have hfiber : z - f ∈ D ⁻¹' minusFiber E := by rwa [mem_preimage, he]
  have hE : z - f ∈ E := (preimage_minus E ▸ hfiber).1
  have hz : z ∈ E + F := Set.mem_add.mpr ⟨z - f, hE, f, hf, sub_add_cancel _ _⟩
  exact Set.disjoint_left.mp hd hz ⟨c, hc, rfl⟩

private theorem advance {C E F : Set UnitAddCircle} {t : UnitAddCircle}
    (hs : CoverState C t E F) : ∃ E' F', CoverState (D '' C) (D t) E' F' := by
  have hsmall := small_doubled hs
  have hE := circleMeasure_fibers hs.compactE
  have hF := circleMeasure_fibers hs.compactF
  have htotal : circleMeasure E + circleMeasure F ≤
      circleMeasure (minusFiber E) + circleMeasure (D '' F) ∨
      circleMeasure E + circleMeasure F ≤
      circleMeasure (minusFiber F) + circleMeasure (D '' E) := by
    by_contra! hn
    linarith [hn.1, hn.2]
  have makeState {A B : Set UnitAddCircle} (hA : IsCompact A) (hB : IsCompact B)
      (hAC : A ⊆ C) (hBC : B ⊆ C)
      (hsum : circleMeasure E + circleMeasure F ≤
        circleMeasure (minusFiber A) + circleMeasure (D '' B))
      (hd : Disjoint (A + B) (translate t (D '' C))) :
      CoverState (D '' C) (D t) (minusFiber A) (D '' B) := by
    have hAs : minusFiber A ⊆ D '' C := image_mono (inter_subset_left.trans hAC)
    have hBs : D '' B ⊆ D '' C := image_mono hBC
    have hlarge := hs.large.trans_le hsum
    exact ⟨hs.compactC.image continuous_circleDouble, compact_minus hA,
      hB.image continuous_circleDouble, hAs, hBs,
      by linarith [circleMeasure_mono hBs], by linarith [circleMeasure_mono hAs],
      hlarge, minus_plus_disjoint hd⟩
  rcases htotal with h | h
  · exact ⟨_, _, makeState hs.compactE hs.compactF hs.subE hs.subF h hs.disjoint⟩
  · exact ⟨_, _, makeState hs.compactF hs.compactE hs.subF hs.subE h
      (by simpa only [add_comm F E] using hs.disjoint)⟩

/-- A closed arc, represented by projecting a real interval to the circle. -/
def closedArc (a b : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Icc a b

private theorem compact_arc (a b : ℝ) : IsCompact (closedArc a b) :=
  isCompact_Icc.image (AddCircle.continuous_mk' 1)

private theorem iterate_double (j : ℕ) (x : UnitAddCircle) :
    (D^[j]) x = 2 ^ j • x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', circleDouble_apply, ih, smul_smul, pow_succ']

private theorem eventually_covers {K : Set UnitAddCircle} {a b : ℝ} (hab : a < b)
    (hK : closedArc a b ⊆ K) :
    ∃ j : ℕ, 0 < j ∧ (D^[j]) '' K = univ := by
  have hlength : 0 < b - a := sub_pos.mpr hab
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (b - a)) (by norm_num : (1 : ℝ) < 2)
  let j := k + 1
  let L : ℝ := (2 : ℝ) ^ j
  have hL : 0 < L := by dsimp [L]; positivity
  have hLong : L * a + 1 ≤ L * b := by
    have h := (div_lt_iff₀ hlength).mp hk
    dsimp [L, j]
    rw [pow_succ]
    nlinarith [show 0 < (2 : ℝ)^k * (b - a) by positivity]
  refine ⟨j, by dsimp [j]; omega, eq_univ_of_univ_subset ?_⟩
  intro x hx
  rw [← AddCircle.coe_image_Icc_eq (1 : ℝ) (L * a)] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hmem : y / L ∈ Icc a b := ⟨(le_div_iff₀ hL).mpr (by linarith [hy.1]),
    (div_le_iff₀ hL).mpr (by linarith [hy.2, hLong])⟩
  refine ⟨(y / L : ℝ), hK ⟨_, hmem, rfl⟩, ?_⟩
  rw [iterate_double, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  change L * (y / L) = y
  field_simp

/-- The covering lemma, for a compact set containing a nondegenerate closed arc. -/
theorem circleCovering_of_arc {K : Set UnitAddCircle} (hK : IsCompact K)
    (hm : 1 / 4 < circleMeasure K) {a b : ℝ} (hab : a < b) (hArc : closedArc a b ⊆ K) :
    K + K - D '' K = univ := by
  refine eq_univ_of_univ_subset ?_
  intro t _
  by_contra ht
  have hd : Disjoint (K + K) (translate t (D '' K)) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨y, hy, rfl⟩
    exact ht (Set.mem_sub.mpr ⟨t + y, hx, y, hy, add_sub_cancel_right t y⟩)
  have hinit : CoverState K t K K :=
    ⟨hK, hK, hK, subset_rfl, subset_rfl, by linarith, by linarith, by linarith, hd⟩
  have hstates : ∀ j : ℕ, ∃ E F, CoverState ((D^[j]) '' K) ((D^[j]) t) E F := by
    intro j
    induction j with
    | zero => exact ⟨K, K, by simpa using hinit⟩
    | succ j ih =>
      obtain ⟨E, F, h⟩ := ih
      obtain ⟨E', F', h'⟩ := advance h
      refine ⟨E', F', ?_⟩
      rw [Function.iterate_succ', image_comp]
      exact h'
  obtain ⟨j, hj, hfull⟩ := eventually_covers hab hArc
  obtain ⟨E, F, h⟩ := hstates (j - 1)
  have hsmall := small_doubled h
  have he : D '' ((D^[j - 1]) '' K) = (D^[j]) '' K := by
    rw [← image_comp, ← Function.iterate_succ', show (j - 1).succ = j by omega]
  rw [he, hfull, circleMeasure_univ] at hsmall
  linarith

/-- The circle covering lemma for finite unions of closed arcs. -/
theorem circleCovering {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hm : 1 / 4 < circleMeasure (⋃ i, closedArc (a i) (b i))) :
    let K := ⋃ i, closedArc (a i) (b i)
    K + K - D '' K = univ := by
  let K := ⋃ i, closedArc (a i) (b i)
  have hK : IsCompact K := isCompact_iUnion fun i => compact_arc (a i) (b i)
  have hex : ∃ i, a i < b i := by
    by_contra! h
    have hzero (i : ι) : circleMeasure (closedArc (a i) (b i)) = 0 := by
      have hs : closedArc (a i) (b i) ⊆ closedBall ((a i : ℝ) : UnitAddCircle) 0 := by
        rintro _ ⟨x, hx, rfl⟩
        have he : x = a i := le_antisymm (hx.2.trans (h i)) hx.1
        simp [he]
      have hle := circleMeasure_mono hs
      rw [circleMeasure_closedBall _ _ le_rfl (by norm_num), mul_zero] at hle
      exact le_antisymm hle ENNReal.toReal_nonneg
    have hbound := measureReal_iUnion_fintype_le (μ := (volume : Measure UnitAddCircle))
      (fun i => closedArc (a i) (b i))
    simp only [hzero, Finset.sum_const_zero] at hbound
    linarith
  obtain ⟨i, hi⟩ := hex
  exact circleCovering_of_arc hK hm hi (subset_iUnion (fun i => closedArc (a i) (b i)) i)

end

end Kravitz
