import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Tactic

/-!
# Arithmetic triangle removal

The uniform abelian-group removal lemma follows from graph triangle removal.
A family of solutions with no repeated coordinate gives edge-disjoint
triangles in the tripartite Cayley graph.
-/

open Finset SimpleGraph
open SimpleGraph.TripartiteFromTriangles

namespace Kravitz

universe u

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Triples from `X × Y × Z` with sum zero. -/
def zeroSumTriples (X Y Z : Finset G) : Finset (G × G × G) :=
  (X ×ˢ (Y ×ˢ Z)).filter fun t => t.1 + t.2.1 + t.2.2 = 0

omit [Fintype G] in
@[simp] theorem mem_zeroSumTriples {X Y Z : Finset G} {a b c : G} :
    (a, b, c) ∈ zeroSumTriples X Y Z ↔ a ∈ X ∧ b ∈ Y ∧ c ∈ Z ∧ a + b + c = 0 := by
  simp only [zeroSumTriples, mem_filter, mem_product]
  tauto

private def Matching (S : Finset (G × G × G)) : Prop :=
  (S : Set (G × G × G)).Pairwise fun s t =>
    s.1 ≠ t.1 ∧ s.2.1 ≠ t.2.1 ∧ s.2.2 ≠ t.2.2

omit [AddCommGroup G] [Fintype G] in
private theorem Matching.eq_of_shared {S : Finset (G × G × G)} (hS : Matching S)
    {s t : G × G × G} (hs : s ∈ S) (ht : t ∈ S)
    (he : s.1 = t.1 ∨ s.2.1 = t.2.1 ∨ s.2.2 = t.2.2) : s = t := by
  by_contra h
  have hd := hS hs ht h
  tauto

private def triangleVertices (x : G × (G × G × G)) : G × G × G :=
  (x.1, x.1 + x.2.1, x.1 + x.2.1 + x.2.2.1)

private def triangleLabels (x : G × G × G) : G × G × G :=
  (x.2.1 - x.1, x.2.2 - x.2.1, x.1 - x.2.2)

omit [Fintype G] [DecidableEq G] in
private theorem labels_vertices (x : G × (G × G × G))
    (h : x.2.1 + x.2.2.1 + x.2.2.2 = 0) : triangleLabels (triangleVertices x) = x.2 := by
  rcases x with ⟨v, a, b, c⟩
  dsimp at h
  simp only [triangleLabels, triangleVertices, Prod.mk.injEq]
  refine ⟨by abel, by abel, ?_⟩
  rw [eq_neg_of_add_eq_zero_right h]
  abel

omit [Fintype G] [DecidableEq G] in
private theorem vertices_labels (x : G × G × G) :
    triangleVertices (x.1, triangleLabels x) = x := by
  rcases x with ⟨a, b, c⟩
  simp only [triangleLabels, triangleVertices, Prod.mk.injEq]
  exact ⟨trivial, by abel, by abel⟩

private def triangleIndices (S : Finset (G × G × G)) : Finset (G × G × G) :=
  (univ ×ˢ S).image triangleVertices

private theorem mem_triangleIndices {S : Finset (G × G × G)}
    (hS : ∀ t ∈ S, t.1 + t.2.1 + t.2.2 = 0) {x : G × G × G} :
    x ∈ triangleIndices S ↔ triangleLabels x ∈ S := by
  constructor
  · rintro hx
    obtain ⟨⟨v, t⟩, hvt, rfl⟩ := mem_image.mp hx
    have ht := (mem_product.mp hvt).2
    rwa [labels_vertices (v, t) (hS t ht)]
  · intro hx
    exact mem_image.mpr ⟨(x.1, triangleLabels x), mem_product.mpr ⟨mem_univ _, hx⟩,
      vertices_labels x⟩

private theorem card_triangleIndices {S : Finset (G × G × G)}
    (hS : ∀ t ∈ S, t.1 + t.2.1 + t.2.2 = 0) :
    (triangleIndices S).card = Fintype.card G * S.card := by
  unfold triangleIndices
  rw [card_image_of_injOn, card_product, card_univ]
  intro x hx y hy he
  apply Prod.ext
  · exact congrArg (fun t : G × G × G => t.1) he
  · have hx' := (mem_product.mp (Finset.mem_coe.mp hx)).2
    have hy' := (mem_product.mp (Finset.mem_coe.mp hy)).2
    simpa only [labels_vertices x (hS x.2 hx'), labels_vertices y (hS y.2 hy')] using
      congrArg triangleLabels he

private theorem explicitDisjoint {S : Finset (G × G × G)} (hM : Matching S)
    (hS : ∀ t ∈ S, t.1 + t.2.1 + t.2.2 = 0) : ExplicitDisjoint (triangleIndices S) := by
  constructor
  · intro a b c a' ht ht'
    have eq := hM.eq_of_shared ((mem_triangleIndices hS).mp ht)
      ((mem_triangleIndices hS).mp ht') (Or.inr (Or.inl rfl))
    have h : b - a = b - a' := congrArg (fun t : G × G × G => t.1) eq
    exact sub_right_inj.mp h
  · intro a b c b' ht ht'
    have eq := hM.eq_of_shared ((mem_triangleIndices hS).mp ht)
      ((mem_triangleIndices hS).mp ht') (Or.inr (Or.inr rfl))
    have h : b - a = b' - a := congrArg (fun t : G × G × G => t.1) eq
    exact sub_left_inj.mp h
  · intro a b c c' ht ht'
    have eq := hM.eq_of_shared ((mem_triangleIndices hS).mp ht)
      ((mem_triangleIndices hS).mp ht') (Or.inl rfl)
    have h : c - b = c' - b := congrArg (fun t : G × G × G => t.2.1) eq
    exact sub_left_inj.mp h

omit [Fintype G] in
private theorem zeroSum_sums (X Y Z : Finset G) :
    ∀ t ∈ zeroSumTriples X Y Z, t.1 + t.2.1 + t.2.2 = 0 := by
  rintro ⟨a, b, c⟩ h
  exact (mem_zeroSumTriples.mp h).2.2.2

private theorem graph_mono {S T : Finset (G × G × G)} (h : S ⊆ T) :
    graph (triangleIndices S) ≤ graph (triangleIndices T) := by
  intro a b hab
  have h' : triangleIndices S ⊆ triangleIndices T :=
    image_subset_image (product_subset_product subset_rfl h)
  cases hab with
  | in₀₁ h => exact .in₀₁ (h' h)
  | in₁₀ h => exact .in₁₀ (h' h)
  | in₀₂ h => exact .in₀₂ (h' h)
  | in₂₀ h => exact .in₂₀ (h' h)
  | in₁₂ h => exact .in₁₂ (h' h)
  | in₂₁ h => exact .in₂₁ (h' h)

private theorem card_graph_cliques (X Y Z : Finset G) :
    ((graph (triangleIndices (zeroSumTriples X Y Z))).cliqueFinset 3).card ≤
      Fintype.card G * (zeroSumTriples X Y Z).card := by
  classical
  rw [← card_triangleIndices (zeroSum_sums X Y Z)]
  rw [← card_map toTriangle]
  apply card_le_card
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
  obtain ⟨a, b, c, he, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
  obtain ⟨c', hc'⟩ := Graph.in₀₁_iff.mp hab
  obtain ⟨b', hb'⟩ := Graph.in₀₂_iff.mp hac
  obtain ⟨a', ha'⟩ := Graph.in₁₂_iff.mp hbc
  have ha := mem_zeroSumTriples.mp ((mem_triangleIndices (zeroSum_sums X Y Z)).mp ha')
  have hb := mem_zeroSumTriples.mp ((mem_triangleIndices (zeroSum_sums X Y Z)).mp hb')
  have hc := mem_zeroSumTriples.mp ((mem_triangleIndices (zeroSum_sums X Y Z)).mp hc')
  refine mem_map.mpr ⟨(a, b, c), ?_, he⟩
  apply (mem_triangleIndices (zeroSum_sums X Y Z)).mpr
  exact mem_zeroSumTriples.mpr ⟨hc.1, ha.2.1, hb.2.2.1, by abel⟩

omit [AddCommGroup G] [Fintype G] in
private theorem exists_matching_cover (S : Finset (G × G × G)) :
    ∃ M ⊆ S, Matching M ∧ ∀ t ∈ S,
      t.1 ∈ M.image Prod.fst ∨
      t.2.1 ∈ M.image (fun s => s.2.1) ∨ t.2.2 ∈ M.image (fun s => s.2.2) := by
  classical
  let P := S.powerset.filter Matching
  have hP : P.Nonempty := ⟨∅, by simp [P, Matching]⟩
  obtain ⟨M, hM, hmax⟩ := exists_max_image P Finset.card hP
  have hMS : M ⊆ S := mem_powerset.mp (mem_filter.mp hM).1
  have hmatch : Matching M := (mem_filter.mp hM).2
  refine ⟨M, hMS, hmatch, ?_⟩
  intro t ht
  by_contra! h
  have hn : t ∉ M := fun hM' => h.1 (mem_image_of_mem _ hM')
  have htM : ∀ s ∈ M, t.1 ≠ s.1 ∧ t.2.1 ≠ s.2.1 ∧ t.2.2 ≠ s.2.2 :=
    fun s hs => ⟨fun e => h.1 (mem_image.mpr ⟨s, hs, e.symm⟩),
      fun e => h.2.1 (mem_image.mpr ⟨s, hs, e.symm⟩),
      fun e => h.2.2 (mem_image.mpr ⟨s, hs, e.symm⟩)⟩
  have hIns : Matching (insert t M) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact htM y hy
    · have he := htM x hx
      exact ⟨Ne.symm he.1, Ne.symm he.2.1, Ne.symm he.2.2⟩
    · exact hmatch hx hy hxy
  have hMem : insert t M ∈ P :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht hMS), hIns⟩
  simpa [card_insert_of_notMem hn] using hmax _ hMem

/-- Uniform removal of zero-sum triples, with a bound on each of the three deletions. -/
theorem arithmeticTriangleRemoval (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (X Y Z : Finset G), ((zeroSumTriples X Y Z).card : ℝ) < δ * (Fintype.card G : ℝ)^2 →
      ∃ U V W : Finset G, (U.card : ℝ) ≤ ρ * Fintype.card G ∧
        (V.card : ℝ) ≤ ρ * Fintype.card G ∧ (W.card : ℝ) ≤ ρ * Fintype.card G ∧
        zeroSumTriples (X \ U) (Y \ V) (Z \ W) = ∅ := by
  let η := ρ / 9
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨triangleRemovalBound η * 27, by positivity, ?_⟩
  intro G _ _ _ X Y Z hcount
  classical
  let S := zeroSumTriples X Y Z
  obtain ⟨M, hMS, hM, hcover⟩ := exists_matching_cover S
  have hMsum : ∀ t ∈ M, t.1 + t.2.1 + t.2.2 = 0 :=
    fun t ht => zeroSum_sums X Y Z t (hMS ht)
  let inst := explicitDisjoint hM hMsum
  have hsmall : (M.card : ℝ) ≤ ρ * (Fintype.card G : ℝ) := by
    by_contra! hlarge
    let n : ℝ := Fintype.card G
    have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
    have hm : η * ((Fintype.card G + Fintype.card G + Fintype.card G)^2 : ℕ) ≤
        ((triangleIndices M).card : ℝ) := by
      rw [card_triangleIndices hMsum]
      push_cast
      change η * (n + n + n)^2 ≤ n * (M.card : ℝ)
      have hmul := mul_le_mul_of_nonneg_left hlarge.le hn.le
      calc
        _ = n * (ρ * n) := by dsimp [η]; ring
        _ ≤ _ := hmul
    have hfar := farFromTriangleFree (triangleIndices M) hm
    have hlower := hfar.le_card_cliqueFinset
    have hsub := Finset.card_le_card (SimpleGraph.cliqueFinset_mono _ (n := 3) (graph_mono hMS))
    have hupper := card_graph_cliques X Y Z
    have hcliques : triangleRemovalBound η * (n + n + n)^3 ≤ n * (S.card : ℝ) := by
      simp only [Fintype.card_sum, Nat.cast_add] at hlower
      have hL : triangleRemovalBound η * (n + n + n)^3 ≤
          (((graph (triangleIndices M)).cliqueFinset 3).card : ℝ) := by
        convert hlower using 2
        ring
      refine hL.trans ((Nat.cast_le.mpr hsub).trans ?_)
      dsimp only [S, n]
      exact_mod_cast hupper
    have hbig : triangleRemovalBound η * 27 * n^2 ≤ (S.card : ℝ) := by
      apply le_of_mul_le_mul_left _ hn
      calc
        n * (triangleRemovalBound η * 27 * n^2) =
            triangleRemovalBound η * (n + n + n)^3 := by ring
        _ ≤ _ := hcliques
    exact (not_lt_of_ge hbig) hcount
  refine ⟨M.image Prod.fst, M.image (fun s => s.2.1), M.image (fun s => s.2.2),
    (Nat.cast_le.mpr card_image_le).trans hsmall,
    (Nat.cast_le.mpr card_image_le).trans hsmall,
    (Nat.cast_le.mpr card_image_le).trans hsmall, ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨a, b, c⟩ ht
  rcases mem_zeroSumTriples.mp ht with ⟨ha, hb, hc, hsum⟩
  rw [mem_sdiff] at ha hb hc
  have hsol : (a, b, c) ∈ S := mem_zeroSumTriples.mpr ⟨ha.1, hb.1, hc.1, hsum⟩
  exact (hcover _ hsol).elim ha.2 (fun h => h.elim hb.2 hc.2)

end Kravitz
