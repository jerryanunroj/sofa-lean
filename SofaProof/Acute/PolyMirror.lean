import SofaProof.Acute.SideLimit
import SofaProof.Acute.CapMirror
import Sofa.QMax

/-!
# Mirror invariance of polygon caps, and Proposition 7.2.3 for the reflection

`R = mirrorθ θ ω` maps `u_φ` to `u_{α(ω) + π/2 − φ}`. It exchanges `α(t)` and `β(ω − t)`
(Lemma 5.3.3). For an angle set `Θ` symmetric under `t ↦ ω − t`, such as the uniform sets
`Θ_n`:

* `isPolyCapθ_mirrorθ`: `R` maps polygon caps with angle set `Θ` to polygon caps;
* `polyNicheθ_mirrorθ`: `N_Θ(RK) = R N_Θ(K)`;
* `defectθ_mirrorθ`: `d_{RK}(α(ω) + π/2 − φ) = d_K(φ)`;
* `armGp_mirrorθ`: `g⁺_{RK}(ω − t) = f⁻_K(t)`, and `edgeLength_mirrorθ`.

Together they give `prop723Refl_of : Prop723 → Prop723Refl`. This is the reflection step in
the proof of Proposition 7.3.2: reflection preserves the defects and exchanges `f^±_{RK}(t)`
with `g^∓_K(ω − t)`.
-/

noncomputable section

namespace AngledSofa.Acute.PolyMirror

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²} {Θ : Finset ℝ}

theorem refl_al (θ ω t : ℝ) : al θ ω + π / 2 - al θ (ω - t) = be t := by
  simp only [al, be]; ring

theorem refl_be (θ ω t : ℝ) : al θ ω + π / 2 - be (ω - t) = al θ t := by
  simp only [al, be]; ring

theorem refl_refl (θ ω φ : ℝ) : al θ ω + π / 2 - (al θ ω + π / 2 - φ) = φ := by ring

theorem mirrorθ_eq (θ ω : ℝ) : mirrorθ θ ω = ⇑(mirrorL (al θ ω)) := rfl

theorem norm_mirrorθ (p : ℝ²) : ‖mirrorθ θ ω p‖ = ‖p‖ := by
  rw [mirrorθ_eq]; exact (mirrorL _).norm_map p

theorem mirrorθ_sub (p q : ℝ²) : mirrorθ θ ω p - mirrorθ θ ω q = mirrorθ θ ω (p - q) := by
  rw [mirrorθ_eq, map_sub]

/-! ## Edges, vertices, corners and arms -/

theorem edgeLength_mirrorθ (K : Set ℝ²) (φ : ℝ) :
    edgeLength (mirrorθ θ ω '' K) φ = edgeLength K (al θ ω + π / 2 - φ) := by
  rw [mirrorθ, edgeLength_mirror]

theorem outerC_mirrorθ (hθ : sin θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    outerC θ (mirrorθ θ ω '' K) (ω - t) = mirrorθ θ ω (outerC θ K t) := by
  apply eq_of_inner_u_al_u_be hθ (t := ω - t)
  · rw [inner_outerC_u_al hθ, inner_mirrorθ_u', supportFn_mirrorθ, refl_al,
      inner_outerC_u_be hθ]
  · rw [inner_outerC_u_be hθ, inner_mirrorθ_u', supportFn_mirrorθ, refl_be,
      inner_outerC_u_al hθ]

/-- `g⁺_{RK}(ω − t) = f⁻_K(t)`. -/
theorem armGp_mirrorθ (hθ : sin θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    armGp θ (mirrorθ θ ω '' K) (ω - t) = armFm θ K t := by
  have h1 : vtxP (mirrorθ θ ω '' K) (be (ω - t)) = mirrorθ θ ω (vtxM K (al θ t)) := by
    rw [mirrorθ, vtxP_mirror, refl_be]
  rw [armGp, armFm, h1, outerC_mirrorθ hθ, mirrorθ_sub, mirrorθ, inner_mirror_v, refl_be,
    ← inner_neg_left, neg_sub]

/-! ## Polygon caps -/

/-- The reflection `φ ↦ α(ω) + π/2 − φ` maps the normals of a polygon cap with a symmetric
angle set to themselves, up to multiples of `2π`. -/
theorem polyCapAngles_reflect (hΘ : ∀ s ∈ Θ, ω - s ∈ Θ) {φ : ℝ}
    (hφ : φ ∈ polyCapAnglesθ θ ω Θ) :
    ∃ φ' ∈ polyCapAnglesθ θ ω Θ, u (al θ ω + π / 2 - φ') = u φ := by
  rcases hφ with ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | hφ) | hφ
  · exact ⟨be (ω - s), Or.inl (Or.inl (Or.inr ⟨ω - s, hΘ s hs, rfl⟩)), by rw [refl_be]⟩
  · refine ⟨al θ (ω - s), Or.inl (Or.inl (Or.inl ⟨ω - s, hΘ s hs, rfl⟩)), ?_⟩
    rw [refl_al]
  · rcases hφ with rfl | rfl
    · exact ⟨π / 2, Or.inl (Or.inr (by simp)), by congr 1; ring⟩
    · exact ⟨al θ ω, Or.inl (Or.inr (by simp)), by congr 1; ring⟩
  · rcases hφ with rfl | rfl
    · refine ⟨3 * π / 2, Or.inr (by simp), ?_⟩
      rw [← u_add_two_pi]; congr 1; ring
    · refine ⟨al θ ω + π, Or.inr (by simp), ?_⟩
      rw [← u_add_two_pi (al θ ω + π / 2 - (al θ ω + π))]; congr 1; ring

/-- The mirror image of a polygon cap with a symmetric angle set is a polygon cap. -/
theorem isPolyCapθ_mirrorθ (hΘ : ∀ s ∈ Θ, ω - s ∈ Θ) (hK : IsPolyCapθ θ ω Θ K) :
    IsPolyCapθ θ ω Θ (mirrorθ θ ω '' K) := by
  refine ⟨hK.1.image_mirrorθ, ?_⟩
  ext p
  simp only [mem_mirrorθ_image, mem_iInter₂, hpLe, mem_ofPred_eq, supportFn_mirrorθ]
  constructor
  · intro hp φ' _
    have := le_supportFn hK.1.isCompact hp (al θ ω + π / 2 - φ')
    rwa [inner_mirrorθ_u', refl_refl] at this
  · intro hp
    rw [hK.2]
    refine mem_iInter₂.2 fun φ hφ => ?_
    obtain ⟨φ', hφ', he⟩ := polyCapAngles_reflect hΘ hφ
    have := hp φ' hφ'
    simp only [hpLe, mem_ofPred_eq]
    rw [← supportFn_congr_u K he, ← he, inner_mirrorθ_u', refl_refl]
    exact this

/-- `N_Θ(RK) = R N_Θ(K)` for a symmetric angle set. -/
theorem polyNicheθ_mirrorθ (hΘ : ∀ s ∈ Θ, ω - s ∈ Θ) (K : Set ℝ²) :
    polyNicheθ θ ω Θ (mirrorθ θ ω '' K) = mirrorθ θ ω '' polyNicheθ θ ω Θ K := by
  ext p
  rw [mem_mirrorθ_image]
  simp only [polyNicheθ, mem_inter_iff, mem_iUnion₂, mirrorθ_mem_fanθ_iff]
  refine and_congr_right fun _ => ⟨fun ⟨t, ht, hpt⟩ => ⟨ω - t, hΘ t ht,
    (mirrorθ_mem_wedgeS_iff K t).2 hpt⟩, fun ⟨s, hs, hps⟩ => ?_⟩
  refine ⟨ω - s, hΘ s hs, ?_⟩
  rw [← mirrorθ_mem_wedgeS_iff K (ω - s), sub_sub_cancel]
  exact hps

theorem line_mirrorθ (K : Set ℝ²) (φ : ℝ) :
    line (al θ ω + π / 2 - φ) (supportFn (mirrorθ θ ω '' K) (al θ ω + π / 2 - φ) - 1) =
      mirrorθ θ ω '' line φ (supportFn K φ - 1) := by
  ext p
  rw [mem_mirrorθ_image]
  simp only [line, mem_ofPred_eq, inner_mirrorθ_u', supportFn_mirrorθ, refl_refl]

theorem injective_mirrorθ : Function.Injective (mirrorθ θ ω) :=
  (mirror_involutive _).injective

theorem hausdorff_mirrorθ (S : Set ℝ²) :
    Measure.hausdorffMeasure 1 (mirrorθ θ ω '' S) = Measure.hausdorffMeasure 1 S := by
  rw [mirrorθ_eq]
  exact (mirrorL (al θ ω)).isometry.hausdorffMeasure_image (Or.inl zero_le_one) S

theorem frontier_mirrorθ (S : Set ℝ²) :
    frontier (mirrorθ θ ω '' S) = mirrorθ θ ω '' frontier S := by
  rw [mirrorθ_eq]
  exact ((mirrorL (al θ ω)).toHomeomorph.image_frontier S).symm

theorem pinned_reflect (φ : ℝ) :
    al θ ω + π / 2 - φ ∈ pinnedθ θ ω ↔ φ ∈ pinnedθ θ ω := by
  simp only [pinnedθ, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith

/-- `τ_{RK}(α(ω) + π/2 − φ) = τ_K(φ)` for a symmetric angle set. -/
theorem tauθ_mirrorθ (hΘ : ∀ s ∈ Θ, ω - s ∈ Θ) (K : Set ℝ²) (φ : ℝ) :
    tauθ θ ω Θ (mirrorθ θ ω '' K) (al θ ω + π / 2 - φ) = tauθ θ ω Θ K φ := by
  unfold tauθ
  rw [polyNicheθ_mirrorθ hΘ, line_mirrorθ, frontier_mirrorθ,
    ← image_inter injective_mirrorθ, ← image_inter injective_mirrorθ, hausdorff_mirrorθ,
    hausdorff_mirrorθ]
  by_cases hp : φ ∈ pinnedθ θ ω
  · rw [if_pos ((pinned_reflect φ).2 hp), if_pos hp, edgeLength_mirrorθ,
      show al θ ω + π / 2 - (al θ ω + π / 2 - φ + π) = φ - π by ring,
      ← edgeLength_add_two_pi K (φ - π), show φ - π + 2 * π = φ + π by ring]
  · rw [if_neg (fun h => hp ((pinned_reflect φ).1 h)), if_neg hp]

/-- `d_{RK}(α(ω) + π/2 − φ) = d_K(φ)` for a symmetric angle set. -/
theorem defectθ_mirrorθ (hΘ : ∀ s ∈ Θ, ω - s ∈ Θ) (K : Set ℝ²) (φ : ℝ) :
    defectθ θ ω Θ (mirrorθ θ ω '' K) (al θ ω + π / 2 - φ) = defectθ θ ω Θ K φ := by
  rw [defectθ, defectθ, tauθ_mirrorθ hΘ, edgeLength_mirrorθ, refl_refl]

/-! ## Proposition 7.2.3 for the reflection -/

/-- The uniform angle sets are symmetric under `t ↦ ω − t`. -/
theorem uniformAngles_symm {n : ℕ} {t : ℝ} (ht : t ∈ uniformAngles ω n) :
    ω - t ∈ uniformAngles ω n := by
  simp only [uniformAngles, Finset.mem_image, Finset.mem_Ioo] at ht ⊢
  obtain ⟨i, ⟨hi0, hin⟩, rfl⟩ := ht
  refine ⟨n - i, ⟨by omega, by omega⟩, ?_⟩
  have hn : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (hi0.trans hin)
    exact this.ne'
  rw [Nat.cast_sub hin.le]
  field_simp

/-- **Proposition 7.2.3 for the reflection**, from Proposition 7.2.3 applied to the mirror
image `RK` at the node `ω − t` (proof of Proposition 7.3.2). -/
theorem prop723Refl_of (h : Prop723) : Prop723Refl := by
  intro θ ω hs R
  obtain ⟨C, N, hCN⟩ := h θ ω hs R
  refine ⟨C, N, fun n K hn hn1 hK hR t ht => ?_⟩
  have hΘ : ∀ s ∈ uniformAngles ω n, ω - s ∈ uniformAngles ω n := fun s hs' =>
    uniformAngles_symm hs'
  have hK' := isPolyCapθ_mirrorθ hΘ hK
  have hR' : ∀ p ∈ mirrorθ θ ω '' K, ‖p‖ ≤ R := by
    rintro _ ⟨p, hp, rfl⟩
    rw [norm_mirrorθ]; exact hR p hp
  have key := hCN n _ hn hn1 hK' hR' (ω - t) (hΘ t ht)
  have e : al θ (ω - t) = al θ ω + π / 2 - be t := by simp only [al, be]; ring
  rw [edgeLength_mirrorθ, refl_al, armGp_mirrorθ hs.sin_ne_zero, e, defectθ_mirrorθ hΘ] at key
  exact key

end AngledSofa.Acute.PolyMirror
