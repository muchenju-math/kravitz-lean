import Kravitz.AlmostPeriod
import Kravitz.Progression
import Kravitz.Removal

/-!
# The density limit for Kravitz sets

We use the same almost-period at a missing value and its translate
to obtain two sparse representation fibers. Removing both fibers
would leave a missing nonconstant progression above density one quarter.
-/

open Finset Filter Function
open scoped Topology

namespace Kravitz

noncomputable section

variable {p : ℕ} [Fact p.Prime]

private def shiftedThird (u c : ZMod p) : ZMod p := -2 * c - u

private theorem shiftedThird_injective (hp : 2 < p) (u : ZMod p) :
    Injective (shiftedThird u) := by
  intro c c' h
  exact mul_right_injective₀ (neg_ne_zero.mpr (two_ne_zero_zmod hp))
    (sub_left_inj.mp h)

private theorem shifted_card (hp : 2 < p) (A : Finset (ZMod p)) (u : ZMod p) :
    (zeroSumTriples A A (A.image (shiftedThird u))).card = (representations A u).card := by
  let e : (ZMod p × ZMod p × ZMod p) ↪ (ZMod p × ZMod p × ZMod p) :=
    ⟨fun t => (t.1, t.2.1, shiftedThird u t.2.2), by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2.1, shiftedThird_injective hp u h.2.2⟩⟩
  have hmap : (representations A u).map e = zeroSumTriples A A (A.image (shiftedThird u)) := by
    ext ⟨a, b, z⟩
    constructor
    · intro h
      obtain ⟨⟨a', b', c'⟩, hmem, he⟩ := mem_map.mp h
      change (a', b', shiftedThird u c') = (a, b, z) at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨ha, hb, hc, hs⟩ := mem_representations.mp hmem
      refine mem_zeroSumTriples.mpr ⟨ha, hb, mem_image_of_mem _ hc, ?_⟩
      unfold shiftedThird
      linear_combination hs
    · intro h
      obtain ⟨ha, hb, hz, hs⟩ := mem_zeroSumTriples.mp h
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
      refine mem_map.mpr ⟨(a, b, c), mem_representations.mpr ⟨ha, hb, hc, ?_⟩, rfl⟩
      unfold shiftedThird at hs
      linear_combination hs
  rw [← hmap, card_map]

private theorem commonDeletion (hp : 2 < p) (A : Finset (ZMod p)) (u : ZMod p)
    {ρ : ℝ} {U V W : Finset (ZMod p)}
    (hU : (U.card : ℝ) ≤ ρ * p) (hV : (V.card : ℝ) ≤ ρ * p)
    (hW : (W.card : ℝ) ≤ ρ * p)
    (hzero : zeroSumTriples (A \ U) (A \ V) (A.image (shiftedThird u) \ W) = ∅) :
    ∃ D : Finset (ZMod p), (D.card : ℝ) ≤ 3 * ρ * p ∧ u ∉ sumset (A \ D) := by
  let E := A.filter fun c => shiftedThird u c ∈ W
  let D := U ∪ V ∪ E
  have hE : E.card ≤ W.card := by
    rw [← card_image_of_injOn (shiftedThird_injective hp u).injOn (s := E)]
    apply card_le_card
    rintro _ hz
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hc).2
  have hcard : D.card ≤ U.card + V.card + E.card := by
    exact (card_union_le (U ∪ V) E).trans (Nat.add_le_add_right (card_union_le U V) _)
  have hcard' : (D.card : ℝ) ≤ U.card + V.card + E.card := by exact_mod_cast hcard
  have hE' : (E.card : ℝ) ≤ ρ * p := (Nat.cast_le.mpr hE).trans hW
  refine ⟨D, by linarith, ?_⟩
  intro h
  obtain ⟨a, ha, b, hb, c, hc, he⟩ := mem_sumset.mp h
  rw [Finset.mem_sdiff] at ha hb hc
  have haU : a ∉ U := fun haU => ha.2 (mem_union_left _ (mem_union_left _ haU))
  have hbV : b ∉ V := fun hbV => hb.2 (mem_union_left _ (mem_union_right _ hbV))
  have hcW : shiftedThird u c ∉ W :=
    fun hcW => hc.2 (mem_union_right _ (mem_filter.mpr ⟨hc.1, hcW⟩))
  have hmem : (a, b, shiftedThird u c) ∈
      zeroSumTriples (A \ U) (A \ V) (A.image (shiftedThird u) \ W) := by
    refine mem_zeroSumTriples.mpr ⟨Finset.mem_sdiff.mpr ⟨ha.1, haU⟩, Finset.mem_sdiff.mpr ⟨hb.1, hbV⟩,
      Finset.mem_sdiff.mpr ⟨mem_image_of_mem _ hc.1, hcW⟩, ?_⟩
    unfold shiftedThird
    linear_combination he
  simp [hzero] at hmem

end

section Density
open scoped Pointwise

/-- For each positive `ε`, every sufficiently large prime has the universal upper bound. -/
theorem eventual_upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ [Fact p.Prime], ∀ A : Finset (ZMod p),
      sumset A ≠ univ → (A.card : ℝ) < (1 / 4 + ε) * (p : ℝ) := by
  let ρ := ε / 12
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨δ, hδ, hremove⟩ := arithmeticTriangleRemoval ρ hρ
  obtain ⟨N, hN⟩ := almostPeriods δ hδ
  refine ⟨max 3 N, ?_⟩
  intro p hp inst A hA
  have hp₂ : 2 < p := (Nat.lt_succ_self 2).trans_le ((le_max_left _ _).trans hp)
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr inst.out.pos
  have hNp := (le_max_right 3 N).trans hp
  obtain ⟨d, hd, hdA⟩ := hN p hNp A
  have hmiss : ∃ t : ZMod p, t ∉ sumset A := by
    by_contra! h
    exact hA (eq_univ_of_forall h)
  obtain ⟨t, ht⟩ := hmiss
  have ht0 := representationCount_zero_of_missing ht
  have hplus : representationCount A (t + d) < δ := by
    have h := hdA t
    rw [ht0, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hminus : representationCount A (t - d) < δ := by
    have h := hdA (t - d)
    rw [sub_add_cancel, ht0, zero_sub, abs_neg] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have makeDeletion (u : ZMod p) (hu : representationCount A u < δ) :
      ∃ D : Finset (ZMod p), (D.card : ℝ) ≤ 3 * ρ * p ∧ u ∉ sumset (A \ D) := by
    have hcount : ((zeroSumTriples A A (A.image (shiftedThird u))).card : ℝ) <
        δ * (Fintype.card (ZMod p) : ℝ)^2 := by
      rw [shifted_card hp₂, ZMod.card]
      exact (div_lt_iff₀ (sq_pos_of_pos hpR)).mp hu
    obtain ⟨U, V, W, hU, hV, hW, hz⟩ := hremove A A (A.image (shiftedThird u)) hcount
    rw [ZMod.card] at hU hV hW
    exact commonDeletion hp₂ A u hU hV hW hz
  obtain ⟨D₁, hD₁, h₁⟩ := makeDeletion (t - d) hminus
  obtain ⟨D₂, hD₂, h₂⟩ := makeDeletion (t + d) hplus
  let B := A \ (D₁ ∪ D₂)
  have hB₁ : B ⊆ A \ D₁ := sdiff_subset_sdiff subset_rfl (subset_union_left)
  have hB₂ : B ⊆ A \ D₂ := sdiff_subset_sdiff subset_rfl (subset_union_right)
  by_contra! hlarge
  have hdiff : (A.card : ℝ) ≤ (B.card : ℝ) + D₁.card + D₂.card := by
    have hcard : A.card ≤ B.card + D₁.card + D₂.card := calc
      _ ≤ B.card + (D₁ ∪ D₂).card := card_le_card_sdiff_add_card
      _ ≤ _ := by simpa only [add_assoc] using Nat.add_le_add_left (card_union_le D₁ D₂) B.card
    exact_mod_cast hcard
  have hB : (p : ℝ) / 4 < B.card := by
    have he : 0 < ε * (p : ℝ) := mul_pos hε hpR
    dsimp only [ρ] at hD₁ hD₂
    nlinarith
  rcases noMissingProgression B hB hd with h | h | h
  · exact h₁ (sumset_mono hB₁ h)
  · exact ht (sumset_mono sdiff_subset h)
  · exact h₂ (sumset_mono hB₂ h)

/-- The maximum density at a prime, viewed as a function on the subtype of primes. -/
noncomputable def primeDensity (p : {p : ℕ // p.Prime}) : ℝ :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  (maximumSize p.val : ℝ) / (p.val : ℝ)

/-- The filter used for the limit contains arbitrarily large primes. -/
theorem primeFilter_neBot :
    NeBot (comap (fun p : {p : ℕ // p.Prime} => p.val) atTop) := by
  apply comap_neBot_iff.mpr
  intro S hS
  obtain ⟨n, hn⟩ := mem_atTop_sets.mp hS
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes n
  exact ⟨⟨p, hprime⟩, hn p hp⟩

/-- The maximum density of Kravitz sets tends to one quarter along the primes. -/
theorem density_limit :
    Tendsto primeDensity (comap (fun p : {p : ℕ // p.Prime} => p.val) atTop) (𝓝 (1 / 4)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventual_upper_bound ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  let P := max (max 3 N) M
  have hP := (eventually_ge_atTop P).comap (fun p : {p : ℕ // p.Prime} => p.val)
  filter_upwards [hP] with p hp
  have inst : Fact p.val.Prime := ⟨p.property⟩
  have hpN : N ≤ p.val := (le_max_right 3 N).trans ((le_max_left _ M).trans hp)
  have hp₃ : 3 ≤ p.val := (le_max_left 3 N).trans ((le_max_left _ M).trans hp)
  have hpR : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
  have hpM : 1 / ε < ((p.val : ℕ) : ℝ) :=
    hM.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hp))
  have hrecip : 1 / ((p.val : ℕ) : ℝ) < ε :=
    (div_lt_iff₀ hpR).mpr (by linarith [(div_lt_iff₀ hε).mp hpM])
  obtain ⟨A, hA, hAmax⟩ := exists_maximumSize p.val
  have hu : primeDensity p < 1 / 4 + ε := by
    unfold primeDensity
    apply (div_lt_iff₀ hpR).mpr
    rw [← hAmax]
    exact hN p.val hpN A hA
  have hl : 1 / 4 - ε < primeDensity p := by
    have hlo := interval_lower_bound hp₃
    have hfloor : (p.val : ℝ) < 4 * (((p.val + 1) / 4 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (show p.val < (4 * ((p.val + 1) / 4) + 3 : ℕ) by omega)
    have hlo' : (((p.val + 1) / 4 : ℕ) : ℝ) ≤ (maximumSize p.val : ℝ) := by exact_mod_cast hlo
    have hlow : 1 / 4 - 1 / ((p.val : ℕ) : ℝ) < primeDensity p := by
      unfold primeDensity
      rw [lt_div_iff₀ hpR, sub_mul, div_mul_cancel₀ _ hpR.ne']
      linarith
    exact (by linarith : 1 / 4 - ε < 1 / 4 - 1 / ((p.val : ℕ) : ℝ)).trans hlow
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Density

end Kravitz
