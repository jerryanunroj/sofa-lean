import Sofa.VertexOrder
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The length–measure identity, part 1: geometry of the boundary pieces

Infrastructure for the identity `H¹(⋃_{ψ ∈ (a, b]} e_K(ψ)) = σ_K((a, b])` (Section 20.2.2;
used in Lemma 20.2.2, Theorem 20.4.2, Theorem 20.6.3 and Proposition 20.6.7).

* `norm_vtxP_sub_le`: the chord is at most the arc, `‖v⁺(b) − v⁺(a)‖ ≤ σ_K((a, b])`
  (from Baek's Theorem 5.2.2, `v⁺(b) − v⁺(a) = ∫_{(a,b]} v_t σ_K(dt)`);
* `norm_vtxM_sub_vtxP_le`: the same with the left vertex `v⁻(b)` and `σ_K((a, b))`;
* `isCompact_normPreIcc`: the part of `∂K` with normals in a closed interval is compact;
* `mem_edge_of_mem_two`: the normal cone of a boundary point is convex (`p ∈ e(ψ) ∩ e(ψ')`,
  `ψ ≤ φ ≤ ψ' < ψ + π` give `p ∈ e(φ)`);
* `not_mem_edge_add_pi`: for a body with interior, no point has opposite outer normals;
* `edge_eq_singleton`: an edge of length zero is the single vertex.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Filter Topology MeasureTheory Sofa
open scoped EuclideanGeometry RealInnerProductSpace ENNReal

variable {K : Set ℝ²}

/-- The part of `∂K` with an outer normal in `V`, `⋃_{ψ ∈ V} e_K(ψ)` (this is `normPre K V`). -/
def normSet (K : Set ℝ²) (V : Set ℝ) : Set ℝ² := ⋃ ψ ∈ V, edge K ψ

theorem mem_normSet {V : Set ℝ} {p : ℝ²} : p ∈ normSet K V ↔ ∃ ψ ∈ V, p ∈ edge K ψ := by
  simp [normSet]

theorem mem_edge_iff {p : ℝ²} {t : ℝ} : p ∈ edge K t ↔ p ∈ K ∧ ⟪p, u t⟫ = supportFn K t :=
  Iff.rfl

/-! ## Chord and arc -/

/-- **The chord is at most the arc**: `‖v⁺(b) − v⁺(a)‖ ≤ σ_K((a, b])`. -/
theorem norm_vtxP_sub_le (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a ≤ b) :
    ‖vtxP K b - vtxP K a‖ ≤ arcFn K b - arcFn K a := by
  rw [vtxP_sub_eq_setIntegral hK hne hab]
  have h := norm_setIntegral_le_of_norm_le_const (μ := sigmaK K) (s := Ioc a b) (f := v)
    (C := 1) (lt_top_iff_ne_top.2 (sigmaK_Ioc_ne_top hK hne a b)) fun t _ => (norm_v t).le
  rw [one_mul, Measure.real, sigmaK_Ioc_toReal hK hne hab] at h
  exact h

/-- `‖v⁻(b) − v⁺(a)‖ ≤ σ_K((a, b)) = arcFn b − |e(b)| − arcFn a` for `a < b`. -/
theorem norm_vtxM_sub_vtxP_le (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a < b) :
    ‖vtxM K b - vtxP K a‖ ≤ arcFn K b - edgeLength K b - arcFn K a := by
  have h1 : Tendsto (fun r => ‖vtxP K r - vtxP K a‖) (𝓝[<] b) (𝓝 ‖vtxM K b - vtxP K a‖) :=
    ((tendsto_vtxP_left hK hne b).sub_const _).norm
  have h2 : Tendsto (fun r => arcFn K r - arcFn K a) (𝓝[<] b)
      (𝓝 (arcFn K b - edgeLength K b - arcFn K a)) :=
    (tendsto_arcFn_nhdsLT hK hne b).sub_const _
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with r hr
  exact norm_vtxP_sub_le hK hne hr.1.le

theorem arcFn_sub_edgeLength_ge (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a < b) :
    arcFn K a ≤ arcFn K b - edgeLength K b := by
  have := norm_vtxM_sub_vtxP_le hK hne hab
  linarith [norm_nonneg (vtxM K b - vtxP K a)]

/-! ## Compactness of the closed pieces -/

/-- `⋃_{ψ ∈ [s, t]} e_K(ψ)` is compact: it is the projection of the compact set
`{(p, ψ) ∈ K × [s, t] : ⟪p, u_ψ⟫ = h_K(ψ)}`. -/
theorem isCompact_normSet_Icc (hK : IsCompact K) (hne : K.Nonempty) (s t : ℝ) :
    IsCompact (normSet K (Icc s t)) := by
  set T : Set (ℝ² × ℝ) := (K ×ˢ Icc s t) ∩ {q | ⟪q.1, u q.2⟫ = supportFn K q.2}
  have hT : IsCompact T := by
    refine (hK.prod isCompact_Icc).inter_right (isClosed_eq ?_ ?_)
    · exact continuous_fst.inner (continuous_u.comp continuous_snd)
    · exact (continuous_supportFn hK hne).comp continuous_snd
  have e : normSet K (Icc s t) = Prod.fst '' T := by
    ext p
    simp only [mem_normSet, mem_edge_iff, mem_image, T, mem_inter_iff, mem_prod,
      Prod.exists, exists_and_right, exists_eq_right, mem_ofPred_eq]
    constructor
    · rintro ⟨ψ, hψ, hp, he⟩; exact ⟨ψ, ⟨hp, hψ⟩, he⟩
    · rintro ⟨ψ, ⟨hp, hψ⟩, he⟩; exact ⟨ψ, hψ, hp, he⟩
  rw [e]
  exact hT.image continuous_fst

/-! ## The normal cone of a boundary point -/

/-- `sin(ψ' − ψ) u_φ = sin(ψ' − φ) u_ψ + sin(φ − ψ) u_ψ'`. -/
theorem sin_smul_u (ψ φ ψ' : ℝ) :
    sin (ψ' - ψ) • u φ = sin (ψ' - φ) • u ψ + sin (φ - ψ) • u ψ' := by
  refine ext_two ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u_coord_zero, u_coord_one,
      sin_sub] <;> ring

/-- **The normal cone is convex**: if `p ∈ e(ψ) ∩ e(ψ')` with `ψ ≤ φ ≤ ψ' < ψ + π`, then
`p ∈ e(φ)`. -/
theorem mem_edge_of_mem_two (hK : IsCompact K) {p : ℝ²} {ψ φ ψ' : ℝ} (hp : p ∈ edge K ψ) (hp' : p ∈ edge K ψ')
    (h1 : ψ ≤ φ) (h2 : φ ≤ ψ') (h3 : ψ' - ψ < π) : p ∈ edge K φ := by
  rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
  · have e1 : φ = ψ := le_antisymm (heq ▸ h2) h1
    rw [e1]; exact hp
  have hs : 0 < sin (ψ' - ψ) := sin_pos_of_pos_of_lt_pi (by linarith) h3
  have hA : 0 ≤ sin (ψ' - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hB : 0 ≤ sin (φ - ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : ∀ q : ℝ², sin (ψ' - ψ) * ⟪q, u φ⟫ =
      sin (ψ' - φ) * ⟪q, u ψ⟫ + sin (φ - ψ) * ⟪q, u ψ'⟫ := by
    intro q
    rw [← inner_smul_right, sin_smul_u, inner_add_right, inner_smul_right, inner_smul_right]
  have hpK : p ∈ K := hp.1
  have hmax : ∀ q ∈ K, ⟪q, u φ⟫ ≤ ⟪p, u φ⟫ := by
    intro q hq
    have hq1 : ⟪q, u ψ⟫ ≤ ⟪p, u ψ⟫ := by rw [hp.2]; exact le_supportFn hK hq ψ
    have hq2 : ⟪q, u ψ'⟫ ≤ ⟪p, u ψ'⟫ := by rw [hp'.2]; exact le_supportFn hK hq ψ'
    have := key q
    have := key p
    have : sin (ψ' - ψ) * ⟪q, u φ⟫ ≤ sin (ψ' - ψ) * ⟪p, u φ⟫ := by nlinarith
    exact le_of_mul_le_mul_left this hs
  refine ⟨hpK, le_antisymm (le_supportFn hK hpK φ) ?_⟩
  exact (supportFn_le_iff hK ⟨p, hpK⟩ φ _).2 hmax

/-- **No opposite normals**: if `K` has an interior point, no point of `K` lies on both
`e(ψ)` and `e(ψ + π)`. -/
theorem not_mem_edge_add_pi (hK : IsCompact K) (hint : (interior K).Nonempty) {p : ℝ²} {ψ : ℝ}
    (hp : p ∈ edge K ψ) (hp' : p ∈ edge K (ψ + π)) : False := by
  obtain ⟨x, hx⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hline : ∀ q ∈ K, ⟪q, u ψ⟫ = ⟪p, u ψ⟫ := by
    intro q hq
    have h1 : ⟪q, u ψ⟫ ≤ ⟪p, u ψ⟫ := by rw [hp.2]; exact le_supportFn hK hq ψ
    have h2 : ⟪q, u (ψ + π)⟫ ≤ ⟪p, u (ψ + π)⟫ := by rw [hp'.2]; exact le_supportFn hK hq _
    rw [u_add_pi, inner_neg_right, inner_neg_right] at h2
    linarith
  have hmem : x + (ε / 2) • u ψ ∈ K := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have e1 := hline _ hmem
  have e2 := hline x (interior_subset hx)
  rw [inner_add_left, inner_smul_left, inner_u_u] at e1
  simp only [conj_trivial, mul_one] at e1
  linarith

/-- The overlap of two pieces: for a body with interior, if `p ∈ e(ψ) ∩ e(ψ')` with
`c₀ ≤ ψ ≤ m ≤ ψ' ≤ c₀ + 2π`, then `p ∈ e(m)` or `p ∈ e(c₀)`. -/
theorem mem_edge_of_overlap (hK : IsCompact K) (hint : (interior K).Nonempty) {p : ℝ²} {c₀ ψ m ψ' : ℝ}
    (hp : p ∈ edge K ψ) (hp' : p ∈ edge K ψ') (h0 : c₀ ≤ ψ) (h1 : ψ ≤ m) (h2 : m ≤ ψ')
    (h3 : ψ' ≤ c₀ + 2 * π) : p ∈ edge K m ∨ p ∈ edge K c₀ := by
  rcases lt_trichotomy (ψ' - ψ) π with h | h | h
  · exact Or.inl (mem_edge_of_mem_two hK hp hp' h1 h2 h)
  · exact (not_mem_edge_add_pi hK hint hp (by rwa [show ψ + π = ψ' by linarith])).elim
  · right
    have hp2 : p ∈ edge K (ψ + 2 * π) := by rwa [edge_add_two_pi]
    have := mem_edge_of_mem_two hK hp' hp2 (φ := c₀ + 2 * π) h3 (by linarith) (by linarith)
    rwa [edge_add_two_pi] at this

/-! ## Edges of length zero -/

theorem edge_eq_singleton (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K) {t : ℝ}
    (h : edgeLength K t = 0) : edge K t = {vtxP K t} := by
  have e : vtxM K t = vtxP K t := by
    have := vtxP_sub_vtxM K t
    rw [h, zero_smul, sub_eq_zero] at this
    exact this.symm
  rw [edge_eq_segment hK hne hcv, e, segment_same]

theorem edgeLength_eq_zero_of_atom (hK : IsCompact K) (hne : K.Nonempty) {t : ℝ}
    (h : sigmaK K {t} = 0) : edgeLength K t = 0 := by
  rw [sigmaK_singleton hK hne, ENNReal.ofReal_eq_zero] at h
  exact le_antisymm h (edgeLength_nonneg hK hne t)

end AngledSofa.Obtuse.PatternI.C2076
