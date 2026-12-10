import SofaProof.Obtuse.PatternII.Crossings
import SofaProof.Obtuse.PatternII.Concavity
import SofaProof.Obtuse.PatternII.TearCap

/-!
# Pattern II: the sharp bound at full height (Theorem 17.8.1)

Theorem 17.8.1 states `Q_II(K) = T(θ) + Ψ(y_K − y_{K_T}) ≤ T(θ)`, with equality only for
horizontal translates of the teardrop cap `K_T`. This file proves the inequality and the
equality case (`thm1781_of`) from the exact identity `QIIIdentity`, using Theorem 17.7.3
(`Concavity.psi_nonpos`).

* `etaK1`, `etaK2`: the two coordinates of `y_K − y_{K_T}` on `[0, γ]`.
* `lipI_etaK1`, `lipI_etaK2`: they are Lipschitz (Lemma 17.1.3(d)).
* `etaK2_zero`, `etaK2_gamma`: `y_K − y_{K_T} ∈ 𝒴` (both endpoints on the horizontal axis).
* `eq_translate_of_eta`: if `y_K − y_{K_T} ≡ (x₀, 0)`, then `K = K_T + (x₀, 0)` (the support data
  determine the cap).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal NNReal

namespace FullTurn

variable {θ : ℝ}

/-- The first coordinate of `y_K − y_{K_T}`. -/
def etaK1 (K : Set ℝ²) (θ t : ℝ) : ℝ := yII K θ t 0 - yII (capT θ) θ t 0

/-- The second coordinate of `y_K − y_{K_T}`. -/
def etaK2 (K : Set ℝ²) (θ t : ℝ) : ℝ := yII K θ t 1 - yII (capT θ) θ t 1

/-- **The identity of Theorem 17.8.1** (track U2b): for every cap `K` of full height,
`Q_II(K) = T(θ) + Ψ(y_K − y_{K_T})`. -/
def QIIIdentity : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ K : Set ℝ², IsCapII θ K → IsFullHeight K →
    QII K θ = Tarea θ + Concavity.Psi θ (etaK1 K θ) (etaK2 K θ)

/-- The teardrop cap has full height: `q(0)` and `q(γ)` lie on the two lines. -/
theorem isFullHeight_capT (h : Teardrop.Angle θ) : IsFullHeight (capT θ) := by
  have hT := teardrop_subset_capT_sdiff h
  have hq : ∀ u ∈ Icc 0 (π - θ), Teardrop.q θ u ∈ capT θ := fun u hu =>
    (hT (subset_convexHull ℝ _ (Or.inr ⟨u, hu, rfl⟩))).1
  refine ⟨⟨_, hq 0 ⟨le_rfl, h.gamma_pos.le⟩, ?_⟩, ⟨_, hq (π - θ) ⟨h.gamma_pos.le, le_rfl⟩, ?_⟩⟩
  · simp [Teardrop.q, Teardrop.A]
  · rw [h.q_end]; simp; norm_num

theorem yII_eq (K : Set ℝ²) (θ t : ℝ) : yII K θ t = qII K θ t + wII θ t := by
  rw [qII, sub_add_cancel]

theorem lipI_wII (θ : ℝ) (i : Fin 2) : Concavity.LipI (π - θ) fun t => wII θ t i := by
  refine Concavity.LipI.of_contDiff ?_
  have : (fun t => wII θ t i) = fun t => (1 + cos θ)⁻¹ * (e1 θ t i + e2 t i) := by
    funext t; simp [wII]; ring
  rw [this]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, e1_zero, e1_one, e2_zero, e2_one] <;>
    fun_prop

theorem lipI_yII {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K)
    (hFH : IsFullHeight K) (i : Fin 2) : Concavity.LipI (π - θ) fun t => yII K θ t i := by
  have e : (fun t => yII K θ t i) = fun t => qII K θ t i + wII θ t i := by
    funext t; rw [yII_eq]; rfl
  rw [e]
  refine Concavity.LipI.add ?_ (lipI_wII θ i)
  fin_cases i
  · obtain ⟨L, hL⟩ := Crossings.lip_q0 h0 h1 hK hFH; exact ⟨L, hL⟩
  · obtain ⟨L, hL⟩ := Crossings.lip_q1 h0 h1 hK hFH; exact ⟨L, hL⟩

theorem angle (h0 : π / 2 < θ) (h1 : θ < π) : Teardrop.Angle θ := ⟨h0.le, h1⟩

section Eta

variable {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K) (hFH : IsFullHeight K)
include h0 h1 hK hFH


theorem lipI_etaK1 : Concavity.LipI (π - θ) (etaK1 K θ) :=
  (lipI_yII h0 h1 hK hFH 0).sub
    (lipI_yII h0 h1 (isCapII_capT h0.le h1) (isFullHeight_capT (angle h0 h1)) 0)

theorem lipI_etaK2 : Concavity.LipI (π - θ) (etaK2 K θ) :=
  (lipI_yII h0 h1 hK hFH 1).sub
    (lipI_yII h0 h1 (isCapII_capT h0.le h1) (isFullHeight_capT (angle h0 h1)) 1)

theorem etaK2_zero : etaK2 K θ 0 = 0 := by
  have hT := isCapII_capT h0.le h1
  have hTF := isFullHeight_capT (angle h0 h1)
  rw [etaK2, yII_eq, yII_eq, PiLp.add_apply, PiLp.add_apply, Crossings.q1_zero h0 h1 hK hFH,
    Crossings.q1_zero h0 h1 hT hTF, sub_self]

theorem etaK2_gamma : etaK2 K θ (π - θ) = 0 := by
  have hT := isCapII_capT h0.le h1
  have hTF := isFullHeight_capT (angle h0 h1)
  rw [etaK2, yII_eq, yII_eq, PiLp.add_apply, PiLp.add_apply, Crossings.q1_gamma h0 h1 hK hFH,
    Crossings.q1_gamma h0 h1 hT hTF, sub_self]

end Eta

/-! ## Caps are determined by their data -/

theorem mem_capII_iff {S : Set ℝ²} {z : ℝ²} :
    z ∈ capII θ S ↔ z ∈ Hc ∧ ∀ t ∈ Icc 0 (π - θ), ⟪z, e1 θ t⟫ ≤ dataA S θ t ∧
      ⟪z, e2 t⟫ ≤ dataB S t := by
  simp only [capII, mem_inter_iff, mem_iInter₂, mem_ofPred_eq]

/-- The horizontal translate of a cap is the cap of the translated data. -/
theorem capII_translate {K : Set ℝ²} (hK : IsCapII θ K) {v : ℝ²} (hv : v 1 = 0) :
    capII θ ((· + v) '' K) = (· + v) '' K := by
  have hne := hK.nonempty
  ext z
  rw [mem_capII_iff]
  have hz : z ∈ (· + v) '' K ↔ z - v ∈ K := by
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro h; exact ⟨z - v, h, by simp⟩
  rw [hz]
  conv_rhs => rw [hK.eq_capII, mem_capII_iff]
  have hH : z ∈ Hc ↔ z - v ∈ Hc := by simp [Hc, hv]
  rw [hH]
  refine and_congr Iff.rfl (forall₂_congr fun t ht => ?_)
  rw [dataA_translate hne (hK.bdd ht).1, dataB_translate hne (hK.bdd ht).2, inner_sub_left,
    inner_sub_left]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- If `y_K = y_{K_T} + (x₀, 0)` on `[0, γ]`, then `K = K_T + (x₀, 0)`: the support data of a
cap determine it (proof of Theorem 17.8.1). -/
theorem eq_translate_of_eta {K : Set ℝ²} (h0 : π / 2 < θ) (h1 : θ < π) (hK : IsCapII θ K)
    {x₀ : ℝ} (hη : ∀ t ∈ Icc 0 (π - θ), yII K θ t = yII (capT θ) θ t + !₂[x₀, 0]) :
    K = (· + !₂[x₀, 0]) '' capT θ := by
  have hs := (Crossings.sinθ_pos h0 h1).ne'
  have hT := isCapII_capT h0.le h1
  have hv : (!₂[x₀, 0] : ℝ²) 1 = 0 := by simp
  have hA : ∀ t ∈ Icc 0 (π - θ), dataA K θ t = dataA ((· + !₂[x₀, 0]) '' capT θ) θ t := by
    intro t ht
    rw [dataA_translate hT.nonempty (hT.bdd ht).1, ← inner_yII_e1 hs, hη t ht, inner_add_left,
      inner_yII_e1 hs]
  have hB : ∀ t ∈ Icc 0 (π - θ), dataB K t = dataB ((· + !₂[x₀, 0]) '' capT θ) t := by
    intro t ht
    rw [dataB_translate hT.nonempty (hT.bdd ht).2, ← inner_yII_e2 hs (θ := θ), hη t ht,
      inner_add_left, inner_yII_e2 hs]
  rw [hK.eq_capII, capII_congr hA hB, capII_translate hT hv]

/-- **Theorem 17.8.1** from the identity `Q_II(K) = T(θ) + Ψ(y_K − y_{K_T})` and
Theorem 17.7.3 (`Concavity.psi_nonpos`). -/
theorem thm1781_of (hI : QIIIdentity) : Thm1781 := by
  intro θ h0 h1 K hK hFH
  have h := angle h0 h1
  have hP := Concavity.psi_nonpos h h0 (lipI_etaK1 h0 h1 hK hFH) (lipI_etaK2 h0 h1 hK hFH)
    (etaK2_zero h0 h1 hK hFH) (etaK2_gamma h0 h1 hK hFH)
  rw [hI θ h0 h1 K hK hFH]
  refine ⟨by linarith [hP.1], fun heq => ?_⟩
  have hz := hP.2 (by linarith)
  refine ⟨etaK1 K θ 0, eq_translate_of_eta h0 h1 hK fun t ht => ?_⟩
  obtain ⟨e1', e2'⟩ := hz t ht
  ext i
  fin_cases i
  · simp only [etaK1] at e1' ⊢; simp; linarith
  · simp only [etaK2] at e2'; simp; linarith

end FullTurn

end AngledSofa.Obtuse
