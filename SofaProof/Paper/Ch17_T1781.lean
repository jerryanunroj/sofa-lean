import SofaProof.Obtuse.PatternII.Identity

/-!
# Theorem 17.8.1 (the sharp bound at full height), as printed

"Let `θ ∈ (π/2, π)`. For every cap `K` of full height,
`Q_II(K) = T(θ) + Ψ(y_K − y_{K_T}) ≤ T(θ)`, with equality if and only if `K` is a horizontal
translate of the teardrop cap `K_T`."

The repository has the identity (`Identity.qIIIdentity`), the inequality and the "only if"
direction (`Identity.thm1781 : Thm1781`). Here we add the "if" direction: for
`K = K_T + (x₀, 0)` the difference `y_K − y_{K_T}` is the constant `(x₀, 0)` on `[0, γ]`, so
`Ψ(y_K − y_{K_T}) = 0` and `Q_II(K) = T(θ)`.

## Main statements

* `FullTurn.isCapII_translate`: a horizontal translate of a cap is a cap.
* `FullTurn.QII_translate_capT`: `Q_II(K_T + (x₀, 0)) = T(θ)`.
* `FullTurn.thm1781_full`: **Theorem 17.8.1**, all of it.
-/

noncomputable section

namespace AngledSofa.Obtuse.FullTurn

open Real Set Sofa MeasureTheory AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ}

/-- A horizontal translate of a cap (Definition 17.1.2) is a cap. -/
theorem isCapII_translate {K : Set ℝ²} (hK : IsCapII θ K) {v : ℝ²} (hv : v 1 = 0) :
    IsCapII θ ((· + v) '' K) where
  isClosed := (Homeomorph.addRight v).isClosedMap _ hK.isClosed
  convex := by
    have : (· + v) '' K = (fun x => v + x) '' K := image_congr fun x _ => add_comm x v
    rw [this]; exact hK.convex.translate v
  nonempty := hK.nonempty.image _
  subset := by
    rintro _ ⟨w, hw, rfl⟩
    have := hK.subset hw
    simp only [Hc, mem_ofPred_eq, PiLp.add_apply, hv, add_zero] at this ⊢
    exact this
  bddAbove := by
    obtain ⟨M, hM⟩ := hK.bddAbove
    refine ⟨M + v 0, ?_⟩
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have := hM ⟨w, hw, rfl⟩
    simp only [PiLp.add_apply]
    linarith
  eq_capII := (capII_translate hK hv).symm

/-- A horizontal translate of a cap of full height has full height. -/
theorem isFullHeight_translate {K : Set ℝ²} (hK : IsFullHeight K) {v : ℝ²} (hv : v 1 = 0) :
    IsFullHeight ((· + v) '' K) := by
  obtain ⟨⟨z₁, hz₁, e₁⟩, ⟨z₂, hz₂, e₂⟩⟩ := hK
  exact ⟨⟨z₁ + v, ⟨z₁, hz₁, rfl⟩, by simp [hv, e₁]⟩, ⟨z₂ + v, ⟨z₂, hz₂, rfl⟩, by simp [hv, e₂]⟩⟩

/-- `Ψ` vanishes on a curve that is a constant `(x₀, 0)` on `[0, γ]`. -/
theorem psi_eq_zero_of_const (hγ : 0 ≤ π - θ) {y1 y2 : ℝ → ℝ} {x₀ : ℝ}
    (h1 : ∀ t ∈ Icc 0 (π - θ), y1 t = x₀) (h2 : ∀ t ∈ Icc 0 (π - θ), y2 t = 0) :
    Concavity.Psi θ y1 y2 = 0 := by
  have hd : ∀ (y : ℝ → ℝ) (c : ℝ), (∀ t ∈ Icc 0 (π - θ), y t = c) →
      ∀ t ∈ Ioo 0 (π - θ), deriv y t = 0 := by
    intro y c hy t ht
    have : y =ᶠ[𝓝 t] fun _ => c := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hy s (Ioo_subset_Icc_self hs)
    rw [this.deriv_eq, deriv_const]
  have hd1 := hd y1 x₀ h1
  have hd2 := hd y2 0 h2
  have i1 : (∫ t in (0 : ℝ)..(π - θ), (y1 t * deriv y2 t - y2 t * deriv y1 t)) = 0 := by
    rw [Concavity.integral_congr_ioo hγ (g := fun _ => 0) (Eventually.of_forall fun t ht => by
      simp only [hd1 t ht, hd2 t ht, h2 t (Ioo_subset_Icc_self ht)]; ring)]
    simp
  have i2 : (∫ t in (0 : ℝ)..(π - θ), ((deriv y1 t * sin (θ + t) - deriv y2 t * cos (θ + t)) ^ 2 +
      (deriv y1 t * sin t - deriv y2 t * cos t) ^ 2)) = 0 := by
    rw [Concavity.integral_congr_ioo hγ (g := fun _ => 0) (Eventually.of_forall fun t ht => by
      simp only [hd1 t ht, hd2 t ht]; ring)]
    simp
  unfold Concavity.Psi
  rw [i1, i2, h1 _ ⟨hγ, le_rfl⟩, h1 _ ⟨le_rfl, hγ⟩]
  simp

/-- **Theorem 17.8.1**, the "if" direction: `Q_II(K_T + (x₀, 0)) = T(θ)`. -/
theorem QII_translate_capT (h0 : π / 2 < θ) (h1 : θ < π) (x₀ : ℝ) :
    QII ((· + !₂[x₀, 0]) '' capT θ) θ = Tarea θ := by
  have hs := (Crossings.sinθ_pos h0 h1).ne'
  have hT := isCapII_capT h0.le h1
  have hTF := isFullHeight_capT (angle h0 h1)
  have hv : (!₂[x₀, 0] : ℝ²) 1 = 0 := by simp
  have hK := isCapII_translate hT hv
  have hKF := isFullHeight_translate hTF hv
  rw [Identity.qIIIdentity θ h0 h1 _ hK hKF, add_eq_left]
  have hy : ∀ t ∈ Icc 0 (π - θ),
      yII ((· + !₂[x₀, 0]) '' capT θ) θ t = yII (capT θ) θ t + !₂[x₀, 0] := fun t ht =>
    yII_translate hs hT.nonempty (hT.bdd ht).1 (hT.bdd ht).2 _
  refine psi_eq_zero_of_const (x₀ := x₀) (by linarith) (fun t ht => ?_) (fun t ht => ?_)
  · rw [etaK1, hy t ht]; simp
  · rw [etaK2, hy t ht]; simp

/-- **Theorem 17.8.1** (the sharp bound at full height). Let `θ ∈ (π/2, π)`. For every cap `K`
of full height, `Q_II(K) = T(θ) + Ψ(y_K − y_{K_T}) ≤ T(θ)`, with equality if and only if `K`
is a horizontal translate of the teardrop cap `K_T`. -/
theorem thm1781_full (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsCapII θ K)
    (hFH : IsFullHeight K) :
    QII K θ = Tarea θ + Concavity.Psi θ (etaK1 K θ) (etaK2 K θ) ∧ QII K θ ≤ Tarea θ ∧
      (QII K θ = Tarea θ ↔ ∃ x₀ : ℝ, K = (· + !₂[x₀, 0]) '' capT θ) := by
  obtain ⟨hle, honly⟩ := Identity.thm1781 θ h0 h1 K hK hFH
  refine ⟨Identity.qIIIdentity θ h0 h1 K hK hFH, hle, honly, ?_⟩
  rintro ⟨x₀, rfl⟩
  exact QII_translate_capT h0 h1 x₀

end AngledSofa.Obtuse.FullTurn
