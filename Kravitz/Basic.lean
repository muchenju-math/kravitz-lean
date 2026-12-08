import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# The representation count and the interval example
-/

open Finset

namespace Kravitz

/-- The sumset `A + A - 2 · A`, where the last operation dilates each element of `A`. -/
def sumset {R : Type*} [Ring R] [DecidableEq R] (A : Finset R) : Finset R :=
  (A ×ˢ (A ×ˢ A)).image fun t => t.1 + t.2.1 - 2 * t.2.2

theorem mem_sumset {R : Type*} [Ring R] [DecidableEq R] {A : Finset R} {u : R} :
    u ∈ sumset A ↔ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b - 2 * c = u := by
  simp only [sumset, mem_image, Prod.exists, mem_product, and_assoc]
  aesop

theorem sumset_mono {R : Type*} [Ring R] [DecidableEq R] {A B : Finset R} (h : A ⊆ B) :
    sumset A ⊆ sumset B :=
  image_subset_image (product_subset_product h (product_subset_product h h))

/-- Ordered representations of `u` by triples in `A`. -/
def representations {p : ℕ} (A : Finset (ZMod p)) (u : ZMod p) : Finset (ZMod p × ZMod p × ZMod p) :=
  (A ×ˢ (A ×ˢ A)).filter fun t => t.1 + t.2.1 - 2 * t.2.2 = u

@[simp] theorem mem_representations {p : ℕ} {A : Finset (ZMod p)} {u a b c : ZMod p} :
    (a, b, c) ∈ representations A u ↔ a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a + b - 2 * c = u := by
  simp only [representations, mem_filter, mem_product]
  tauto

theorem mem_sumset_iff_representations_nonempty {p : ℕ} {A : Finset (ZMod p)} {u : ZMod p} :
    u ∈ sumset A ↔ (representations A u).Nonempty := by
  rw [mem_sumset]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, h⟩
    exact ⟨(a, b, c), mem_representations.mpr ⟨ha, hb, hc, h⟩⟩
  · rintro ⟨⟨a, b, c⟩, h⟩
    rcases mem_representations.mp h with ⟨ha, hb, hc, he⟩
    exact ⟨a, ha, b, hb, c, hc, he⟩

/-- The representation count with the normalization `p⁻²` from the manuscript. -/
noncomputable def representationCount {p : ℕ} (A : Finset (ZMod p)) (u : ZMod p) : ℝ :=
  (representations A u).card / (p : ℝ)^2

theorem representationCount_zero_of_missing {p : ℕ} {A : Finset (ZMod p)} {u : ZMod p}
    (h : u ∉ sumset A) : representationCount A u = 0 := by
  rw [mem_sumset_iff_representations_nonempty, not_nonempty_iff_eq_empty] at h
  simp [representationCount, h]

/-- The maximum cardinality of a Kravitz set in `ℤ/pℤ`. -/
def maximumSize (p : ℕ) [NeZero p] : ℕ :=
  (univ.powerset.filter fun A : Finset (ZMod p) => sumset A ≠ univ).sup card

theorem card_le_maximumSize {p : ℕ} [NeZero p] {A : Finset (ZMod p)} (hA : sumset A ≠ univ) :
    A.card ≤ maximumSize p :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hA⟩)

theorem exists_maximumSize (p : ℕ) [NeZero p] :
    ∃ A : Finset (ZMod p), sumset A ≠ univ ∧ A.card = maximumSize p := by
  let family := univ.powerset.filter fun A : Finset (ZMod p) => sumset A ≠ univ
  have hne : family.Nonempty := ⟨∅, by
    simp [family, sumset]
    exact (Finset.univ_nonempty (α := ZMod p)).ne_empty.symm⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image family card hne
  have hK := (mem_filter.mp hA).2
  refine ⟨A, hK, le_antisymm (card_le_maximumSize hK) ?_⟩
  exact Finset.sup_le fun B hB => hmax B hB

/-- The interval `{0, …, ⌊(p+1)/4⌋ - 1}` in the manuscript. -/
def intervalExample (p : ℕ) : Finset (ZMod p) :=
  (range ((p + 1) / 4)).image fun j : ℕ => (j : ZMod p)

theorem intervalExample_card {p : ℕ} [NeZero p] :
    (intervalExample p).card = (p + 1) / 4 := by
  unfold intervalExample
  rw [card_image_of_injOn, card_range]
  intro a ha b hb h
  have ha' := mem_range.mp (Finset.mem_coe.mp ha)
  have hb' := mem_range.mp (Finset.mem_coe.mp hb)
  have ha'' : a < p := by omega
  have hb'' : b < p := by omega
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha'', Nat.mod_eq_of_lt hb''] using hv

theorem intervalExample_missing {p : ℕ} [NeZero p] (hp : 3 ≤ p) :
    sumset (intervalExample p) ≠ univ := by
  let m : ℕ := (p + 1) / 4
  let r : ℤ := 2 * ((m : ℤ) - 1)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hr : 0 ≤ r := by dsimp [r]; omega
  have hbound : 2 * r + 1 < (p : ℤ) := by dsimp [r, m]; omega
  have hsubset : sumset (intervalExample p) ⊆
      (Icc (-r) r).image (fun z : ℤ => (z : ZMod p)) := by
    intro x hx
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := mem_sumset.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hc
    have hi' : i < m := mem_range.mp hi
    have hj' : j < m := mem_range.mp hj
    have hk' : k < m := mem_range.mp hk
    refine mem_image.mpr ⟨(i : ℤ) + j - 2 * k, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · dsimp [r]; omega
    · dsimp [r]; omega
    · push_cast; rfl
  have hcard : (sumset (intervalExample p)).card ≤ (2 * r + 1).toNat := by
    refine (card_le_card hsubset).trans (card_image_le.trans ?_)
    rw [Int.card_Icc, show r + 1 - -r = 2 * r + 1 by ring]
  intro hall
  rw [hall, card_univ, ZMod.card] at hcard
  omega

theorem interval_lower_bound {p : ℕ} [NeZero p] (hp : 3 ≤ p) :
    (p + 1) / 4 ≤ maximumSize p := by
  rw [← intervalExample_card]
  exact card_le_maximumSize (intervalExample_missing hp)

end Kravitz
