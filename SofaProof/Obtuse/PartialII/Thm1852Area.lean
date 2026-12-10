import SofaProof.Obtuse.PartialII.Translate
import SofaProof.Obtuse.PatternII.Identity

/-!
# Theorem 18.5.2: the area of a `ϰ`-cap

For `π/2 < θ < π`, `0 < ϰ < γ` and a `ϰ`-cap `K`, the support data after time `ϰ` are those of
two vertices. The upper wall is supported at `P⁺ = (P₁, 1/2)`, the corner of the line
`e₁(ϰ) · z = a(ϰ)` with `z₂ = 1/2` (`PplusK`). The lower wall is supported at the tip `V`, the
intersection of the lines `e₁(0) · z = a(0)` and `e₂(ϰ) · z = b(ϰ)` (`tipK`). Both points lie in
`K` (`PplusK_mem`, `tipK_mem`). So `a(t) = e₁(t) · P⁺` and `b(t) = e₂(t) · V` for
`ϰ ≤ t ≤ γ` (`dataA_eq_PplusK`, `dataB_eq_tipK`).

With Lemma 17.5.4 (`SupportII.integral_xK`), this gives the area formula used in Section 18.5
(`integral_xK_kappa`):
`∫ x_K = ½ ∫_0^ϰ (a² − a'²) + ½ ∫_0^ϰ (b² − b'²) + ½ (a(ϰ) (v₁(ϰ) · P⁺) + P₁/2)
  + ½ (b(ϰ) (v₂(ϰ) · V) − a(0) (v₁(0) · V))`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute intervalIntegral Filter Topology
open scoped RealInnerProductSpace Interval

namespace PartialQ

/-- The upper corner `P⁺ = (P₁, 1/2)` of a `ϰ`-cap, on the line `e₁(ϰ) · z = a(ϰ)`. -/
def PplusK (K : Set ℝ²) (θ κ : ℝ) : ℝ² :=
  !₂[(dataA K θ κ + cos (θ + κ) / 2) / sin (θ + κ), 1 / 2]

/-- The tip `V` of a `ϰ`-cap: `e₁(0) · V = a(0)` and `e₂(ϰ) · V = b(ϰ)`. -/
def tipK (K : Set ℝ²) (θ κ : ℝ) : ℝ² :=
  !₂[(cos θ * dataB K κ - cos κ * dataA K θ 0) / sin (κ - θ),
    (sin θ * dataB K κ - sin κ * dataA K θ 0) / sin (κ - θ)]

/-! ## Linear identities between the wall normals -/

theorem inner_e1' (z : ℝ²) (θ t : ℝ) : ⟪z, e1 θ t⟫ = z 0 * sin (θ + t) - z 1 * cos (θ + t) := by
  rw [inner_eq]; simp; ring

theorem inner_e2' (z : ℝ²) (t : ℝ) : ⟪z, e2 t⟫ = z 0 * sin t - z 1 * cos t := by
  rw [inner_eq]; simp; ring

/-- `e₁(t)` in terms of `e₁(ϰ)` and `(0, 1)`. -/
theorem J1 (z : ℝ²) (θ κ t : ℝ) :
    sin (θ + κ) * ⟪z, e1 θ t⟫ = sin (θ + t) * ⟪z, e1 θ κ⟫ + sin (t - κ) * z 1 := by
  rw [inner_e1', inner_e1', sin_sub, sin_add, cos_add, sin_add, cos_add]
  ring_nf; simp only [sin_sq]; ring

/-- `e₂(t)` in terms of `e₂(ϰ)` and `e₁(0)`. -/
theorem J2 (z : ℝ²) (θ κ t : ℝ) :
    sin (θ - κ) * ⟪z, e2 t⟫ = sin (θ - t) * ⟪z, e2 κ⟫ + sin (t - κ) * ⟪z, e1 θ 0⟫ := by
  rw [inner_e2', inner_e2', inner_e1', add_zero, sin_sub, sin_sub, sin_sub]
  ring

/-- `e₂(s)` in terms of `e₁(ϰ)` and `(0, 1)`. -/
theorem J4 (z : ℝ²) (θ κ s : ℝ) :
    sin (θ + κ) * ⟪z, e2 s⟫ = sin s * ⟪z, e1 θ κ⟫ - sin (θ + κ - s) * z 1 := by
  rw [inner_e2', inner_e1', sin_sub, sin_add, cos_add]
  ring

/-- `e₁(s)` in terms of `e₁(0)` and `(0, 1)`. -/
theorem J5 (z : ℝ²) (θ s : ℝ) :
    sin θ * ⟪z, e1 θ s⟫ = sin (θ + s) * ⟪z, e1 θ 0⟫ + sin s * z 1 := by
  rw [inner_e1', inner_e1', add_zero, sin_add, cos_add]
  ring_nf; simp only [sin_sq]; ring

/-- `e₂(s)` in terms of `e₂(ϰ)` and `(0, 1)`. -/
theorem J6 (z : ℝ²) (κ s : ℝ) :
    sin κ * ⟪z, e2 s⟫ = sin s * ⟪z, e2 κ⟫ - sin (κ - s) * z 1 := by
  rw [inner_e2', inner_e2', sin_sub]
  ring

/-- `e₂(ϰ)` in terms of `e₁(0)` and `(0, 1)`. -/
theorem J7 (z : ℝ²) (θ κ : ℝ) :
    sin θ * ⟪z, e2 κ⟫ = sin κ * ⟪z, e1 θ 0⟫ + sin (κ - θ) * z 1 := by
  rw [inner_e2', inner_e1', add_zero, sin_sub]
  ring

section Cap

variable {θ κ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hκ0 : 0 < κ) (hκ1 : κ < π - θ)

include h0 h1 hκ0 hκ1

omit h1 in
theorem sin_add_kappa_pos : 0 < sin (θ + κ) :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)

omit h1 in
theorem sin_sub_kappa_pos : 0 < sin (θ - κ) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

omit h1 in
theorem sin_kappa_pos : 0 < sin κ :=
  sin_pos_of_pos_of_lt_pi hκ0 (by linarith)

variable {K : Set ℝ²} (hK : IsCapK θ κ K)
include hK

omit h1 hK in
theorem PplusK_e1 : ⟪PplusK K θ κ, e1 θ κ⟫ = dataA K θ κ := by
  have hs := (sin_add_kappa_pos h0 hκ0 hκ1).ne'
  rw [inner_e1']; simp [PplusK]; field_simp; ring

/-- **The upper corner `P⁺` lies in `K`.** -/
theorem PplusK_mem : PplusK K θ κ ∈ K := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hI := hK.isCapII h1 hθ hκ1.le
  have hS := sin_add_kappa_pos h0 hκ0 hκ1
  obtain ⟨xt, hxt⟩ := Crossings.exists_trunc hI hθ hK.fullHeight
  have iκ : κ ∈ Icc 0 (π - θ) := ⟨hκ0.le, hκ1.le⟩
  obtain ⟨A, hA, -, hAe⟩ := Crossings.exists_contactA h0 h1 hI hK.fullHeight xt hxt iκ
  have hPe := PplusK_e1 (K := K) h0 hκ0 hκ1
  have hP1 : PplusK K θ κ 1 = 1 / 2 := by simp [PplusK]
  have hA1 : A 1 ≤ 1 / 2 := (hK.subset hA).2
  suffices hm : PplusK K θ κ ∈ capK θ κ K by rwa [← hK.eq_capK] at hm
  refine ⟨⟨by rw [hP1]; norm_num, by rw [hP1]⟩, mem_iInter₂.2 fun s hs => ⟨?_, ?_⟩⟩
  · have hle := le_dataA (hK.bdd hs).1 hA
    have k1 := J1 (PplusK K θ κ) θ κ s
    have k2 := J1 A θ κ s
    rw [hPe, hP1] at k1
    rw [hAe] at k2
    have hsn : sin (s - κ) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hs.2]) (by linarith [hs.1, pi_pos])
    have : sin (θ + κ) * ⟪PplusK K θ κ, e1 θ s⟫ ≤ sin (θ + κ) * ⟪A, e1 θ s⟫ := by
      nlinarith [mul_le_mul_of_nonpos_left hA1 hsn]
    exact (le_of_mul_le_mul_left this hS).trans hle
  · have hle := le_dataB (hK.bdd hs).2 hA
    have k1 := J4 (PplusK K θ κ) θ κ s
    have k2 := J4 A θ κ s
    rw [hPe, hP1] at k1
    rw [hAe] at k2
    have hsn : 0 ≤ sin (θ + κ - s) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2]) (by linarith [hs.1])
    have : sin (θ + κ) * ⟪PplusK K θ κ, e2 s⟫ ≤ sin (θ + κ) * ⟪A, e2 s⟫ := by
      nlinarith [mul_le_mul_of_nonneg_left hA1 hsn]
    exact (le_of_mul_le_mul_left this hS).trans hle

/-- After time `ϰ` the upper wall is supported at `P⁺`. -/
theorem dataA_eq_PplusK {t : ℝ} (ht : t ∈ Icc κ (π - θ)) :
    dataA K θ t = ⟪PplusK K θ κ, e1 θ t⟫ := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hI := hK.isCapII h1 hθ hκ1.le
  have hS := sin_add_kappa_pos h0 hκ0 hκ1
  have ht' : t ∈ Icc 0 (π - θ) := ⟨by linarith [ht.1], ht.2⟩
  refine le_antisymm (csSup_le ⟨_, _, hK.nonempty.some_mem, rfl⟩ ?_)
    (le_dataA (hI.bdd ht').1 (PplusK_mem h0 h1 hκ0 hκ1 hK))
  rintro _ ⟨z, hz, rfl⟩
  have iκ : κ ∈ Icc 0 κ := ⟨hκ0.le, le_rfl⟩
  have hle := le_dataA (hK.bdd iκ).1 hz
  have hz1 : z 1 ≤ 1 / 2 := (hK.subset hz).2
  have k1 := J1 (PplusK K θ κ) θ κ t
  have k2 := J1 z θ κ t
  have hP1 : PplusK K θ κ 1 = 1 / 2 := by simp [PplusK]
  rw [PplusK_e1 (K := K) h0 hκ0 hκ1, hP1] at k1
  have hs1 : 0 ≤ sin (θ + t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hs2 : 0 ≤ sin (t - κ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
  have : sin (θ + κ) * ⟪z, e1 θ t⟫ ≤ sin (θ + κ) * ⟪PplusK K θ κ, e1 θ t⟫ := by
    nlinarith [mul_le_mul_of_nonneg_left hz1 hs2, mul_le_mul_of_nonneg_left hle hs1]
  exact le_of_mul_le_mul_left this hS

omit h1 hK in
theorem tipK_e1 : ⟪tipK K θ κ, e1 θ 0⟫ = dataA K θ 0 := by
  have hs : sin (κ - θ) ≠ 0 := by
    rw [show κ - θ = -(θ - κ) by ring, sin_neg]
    exact neg_ne_zero.2 (sin_sub_kappa_pos h0 hκ0 hκ1).ne'
  rw [inner_e1']; simp only [tipK, add_zero]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  rw [sin_sub]; ring

omit h1 hK in
theorem tipK_e2 : ⟪tipK K θ κ, e2 κ⟫ = dataB K κ := by
  have hs : sin (κ - θ) ≠ 0 := by
    rw [show κ - θ = -(θ - κ) by ring, sin_neg]
    exact neg_ne_zero.2 (sin_sub_kappa_pos h0 hκ0 hκ1).ne'
  rw [inner_e2']; simp only [tipK]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  rw [sin_sub]; ring

omit h1 hK in
theorem sin_kappa_sub_neg : sin (κ - θ) < 0 := by
  rw [show κ - θ = -(θ - κ) by ring, sin_neg]
  exact neg_neg_of_pos (sin_sub_kappa_pos h0 hκ0 hκ1)

/-- **The tip `V` lies in `K`.** -/
theorem tipK_mem : tipK K θ κ ∈ K := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hI := hK.isCapII h1 hθ hκ1.le
  have hs := Crossings.sinθ_pos h0 h1
  have hsk := sin_kappa_pos h0 hκ0 hκ1
  have hn := sin_kappa_sub_neg h0 hκ0 hκ1
  obtain ⟨xt, hxt⟩ := Crossings.exists_trunc hI hθ hK.fullHeight
  have i0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, by linarith⟩
  have iκ : κ ∈ Icc 0 (π - θ) := ⟨hκ0.le, hκ1.le⟩
  have iκ' : κ ∈ Icc 0 κ := ⟨hκ0.le, le_rfl⟩
  have i0' : (0 : ℝ) ∈ Icc 0 κ := ⟨le_rfl, hκ0.le⟩
  obtain ⟨A, hA, -, hAe⟩ := Crossings.exists_contactA h0 h1 hI hK.fullHeight xt hxt i0
  obtain ⟨C, hC, -, hCe⟩ := Crossings.exists_contactC h0 h1 hI hK.fullHeight xt hxt iκ
  have hA2 := le_dataB (hK.bdd iκ').2 hA
  have hC1 := le_dataA (hK.bdd i0').1 hC
  have hV1 := tipK_e1 (K := K) h0 hκ0 hκ1
  have hV2 := tipK_e2 (K := K) h0 hκ0 hκ1
  set V := tipK K θ κ
  have kV := J7 V θ κ
  have kA := J7 A θ κ
  have kC := J7 C θ κ
  rw [hV1, hV2] at kV
  rw [hAe] at kA
  rw [hCe] at kC
  have hVA : V 1 ≤ A 1 := by
    have : sin (κ - θ) * A 1 ≤ sin (κ - θ) * V 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hA2 hs.le]
    exact (mul_le_mul_left_of_neg hn).1 this
  have hCV : C 1 ≤ V 1 := by
    have : sin (κ - θ) * V 1 ≤ sin (κ - θ) * C 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hC1 hsk.le]
    exact (mul_le_mul_left_of_neg hn).1 this
  have hAH := hK.subset hA
  have hCH := hK.subset hC
  simp only [Hc, mem_ofPred_eq] at hAH hCH
  suffices hm : V ∈ capK θ κ K by rwa [← hK.eq_capK] at hm
  refine ⟨⟨by linarith [hCH.1], by linarith [hAH.2]⟩, mem_iInter₂.2 fun s hs' => ⟨?_, ?_⟩⟩
  · have hle := le_dataA (hK.bdd hs').1 hA
    have k1 := J5 V θ s
    have k2 := J5 A θ s
    rw [hV1] at k1
    rw [hAe] at k2
    have hss : 0 ≤ sin s :=
      sin_nonneg_of_nonneg_of_le_pi hs'.1 (by linarith [hs'.2])
    have : sin θ * ⟪V, e1 θ s⟫ ≤ sin θ * ⟪A, e1 θ s⟫ := by
      nlinarith [mul_le_mul_of_nonneg_left hVA hss]
    exact (le_of_mul_le_mul_left this hs).trans hle
  · have hle := le_dataB (hK.bdd hs').2 hC
    have k1 := J6 V κ s
    have k2 := J6 C κ s
    rw [hV2] at k1
    rw [hCe] at k2
    have hss : 0 ≤ sin (κ - s) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hs'.2]) (by linarith [hs'.1])
    have : sin κ * ⟪V, e2 s⟫ ≤ sin κ * ⟪C, e2 s⟫ := by
      nlinarith [mul_le_mul_of_nonneg_left hCV hss]
    exact (le_of_mul_le_mul_left this hsk).trans hle

/-- After time `ϰ` the lower wall is supported at the tip `V`. -/
theorem dataB_eq_tipK {t : ℝ} (ht : t ∈ Icc κ (π - θ)) :
    dataB K t = ⟪tipK K θ κ, e2 t⟫ := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hI := hK.isCapII h1 hθ hκ1.le
  have hS := sin_sub_kappa_pos h0 hκ0 hκ1
  have ht' : t ∈ Icc 0 (π - θ) := ⟨by linarith [ht.1], ht.2⟩
  refine le_antisymm (csSup_le ⟨_, _, hK.nonempty.some_mem, rfl⟩ ?_)
    (le_dataB (hI.bdd ht').2 (tipK_mem h0 h1 hκ0 hκ1 hK))
  rintro _ ⟨z, hz, rfl⟩
  have iκ : κ ∈ Icc 0 κ := ⟨hκ0.le, le_rfl⟩
  have i0 : (0 : ℝ) ∈ Icc 0 κ := ⟨le_rfl, hκ0.le⟩
  have hle1 := le_dataB (hK.bdd iκ).2 hz
  have hle2 := le_dataA (hK.bdd i0).1 hz
  have k1 := J2 (tipK K θ κ) θ κ t
  have k2 := J2 z θ κ t
  rw [tipK_e1 (K := K) h0 hκ0 hκ1, tipK_e2 (K := K) h0 hκ0 hκ1] at k1
  have hs1 : 0 ≤ sin (θ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have hs2 : 0 ≤ sin (t - κ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
  have : sin (θ - κ) * ⟪z, e2 t⟫ ≤ sin (θ - κ) * ⟪tipK K θ κ, e2 t⟫ := by
    nlinarith [mul_le_mul_of_nonneg_left hle1 hs1, mul_le_mul_of_nonneg_left hle2 hs2]
  exact le_of_mul_le_mul_left this hS

end Cap

/-! ## The area formula -/

/-- On an interval where `g(t) = p sin(φ + t) − q cos(φ + t)` (the support function of one
vertex), `∫ (g² − g'²) = [−g g']`. -/
theorem integral_vertex {α β φ p q : ℝ} (hab : α ≤ β) {g : ℝ → ℝ}
    (heq : ∀ t ∈ Icc α β, g t = p * sin (φ + t) - q * cos (φ + t)) :
    ∫ t in α..β, (g t ^ 2 - deriv g t ^ 2) =
      (p * sin (φ + α) - q * cos (φ + α)) * (p * cos (φ + α) + q * sin (φ + α)) -
        (p * sin (φ + β) - q * cos (φ + β)) * (p * cos (φ + β) + q * sin (φ + β)) := by
  have hf : ∀ t, HasDerivAt (fun t => p * sin (φ + t) - q * cos (φ + t))
      (p * cos (φ + t) + q * sin (φ + t)) t := fun t => by
    have h1 := ((Identity.hasDerivAt_sin_add φ t).const_mul p).sub
      ((Identity.hasDerivAt_cos_add φ t).const_mul q)
    exact h1.congr_deriv (by ring)
  have hae : ∀ᵐ t ∂volume, t ∈ Ι α β → g t ^ 2 - deriv g t ^ 2 =
      (p * sin (φ + t) - q * cos (φ + t)) ^ 2 - (p * cos (φ + t) + q * sin (φ + t)) ^ 2 := by
    filter_upwards [Measure.ae_ne volume β] with t htb ht
    rw [uIoc_of_le hab] at ht
    have ht' : t ∈ Ioo α β := ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    have hev : g =ᶠ[𝓝 t] fun s => p * sin (φ + s) - q * cos (φ + s) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht'.1 ht'.2)
        fun s hs => heq s (Ioo_subset_Icc_self hs)
    rw [((hf t).congr_of_eventuallyEq hev).deriv, heq t (Ioo_subset_Icc_self ht')]
  rw [intervalIntegral.integral_congr_ae hae]
  have hd : ∀ t ∈ uIcc α β, HasDerivAt
      (fun t => -((p * sin (φ + t) - q * cos (φ + t)) * (p * cos (φ + t) + q * sin (φ + t))))
      ((p * sin (φ + t) - q * cos (φ + t)) ^ 2 - (p * cos (φ + t) + q * sin (φ + t)) ^ 2) t := by
    intro t _
    have h2 := ((Identity.hasDerivAt_cos_add φ t).const_mul p).add
      ((Identity.hasDerivAt_sin_add φ t).const_mul q)
    exact ((hf t).mul h2).neg.congr_deriv (by simp only [Pi.add_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  ring

section Area

variable {θ κ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hκ0 : 0 < κ) (hκ1 : κ < π - θ)
  {K : Set ℝ²} (hK : IsCapK θ κ K)
include h0 h1 hκ0 hκ1 hK

theorem lipI_dataA : Concavity.LipI (π - θ) (dataA K θ) := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hI := hK.isCapII h1 hθ hκ1.le
  have hs' := (Crossings.sinθ_pos h0 h1).ne'
  have ly0 := FullTurn.lipI_yII h0 h1 hI hK.fullHeight 0
  have ly1 := FullTurn.lipI_yII h0 h1 hI hK.fullHeight 1
  rw [show dataA K θ = _ from funext (Identity.dataA_eq' hs' K)]
  exact Concavity.LipI.sub (Concavity.LipI.mul (Concavity.LipI.of_contDiff (by fun_prop)) ly0)
    (Concavity.LipI.mul (Concavity.LipI.of_contDiff (by fun_prop)) ly1)

theorem lipI_dataB : Concavity.LipI (π - θ) (dataB K) := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hI := hK.isCapII h1 hθ hκ1.le
  have hs' := (Crossings.sinθ_pos h0 h1).ne'
  have ly0 := FullTurn.lipI_yII h0 h1 hI hK.fullHeight 0
  have ly1 := FullTurn.lipI_yII h0 h1 hI hK.fullHeight 1
  rw [show dataB K = _ from funext (Identity.dataB_eq' hs' K)]
  exact Concavity.LipI.sub (Concavity.LipI.mul (Concavity.LipI.of_contDiff (by fun_prop)) ly0)
    (Concavity.LipI.mul (Concavity.LipI.of_contDiff (by fun_prop)) ly1)

omit h0 h1 hK in
/-- Splitting `∫_0^γ (f² − f'²)` at `ϰ`. -/
theorem integral_split {f : ℝ → ℝ} (hf : Concavity.LipI (π - θ) f) :
    ∫ t in (0 : ℝ)..(π - θ), (f t ^ 2 - deriv f t ^ 2) =
      (∫ t in (0 : ℝ)..κ, (f t ^ 2 - deriv f t ^ 2)) +
        ∫ t in κ..(π - θ), (f t ^ 2 - deriv f t ^ 2) := by
  have hγ : 0 ≤ π - θ := by linarith
  have hi : IntervalIntegrable (fun t => f t ^ 2 - deriv f t ^ 2) volume 0 (π - θ) :=
    (((Concavity.BM.of_lip hf).pow 2).sub ((Concavity.BM.deriv hf).pow 2)).ii hγ
  refine (intervalIntegral.integral_add_adjacent_intervals (hi.mono_set ?_) (hi.mono_set ?_)).symm
  · rw [uIcc_of_le hκ0.le, uIcc_of_le hγ]; exact Icc_subset_Icc le_rfl hκ1.le
  · rw [uIcc_of_le hκ1.le, uIcc_of_le hγ]; exact Icc_subset_Icc hκ0.le le_rfl

/-- **The area of a `ϰ`-cap** (Lemma 17.5.4 with the vertex data after time `ϰ`):
`∫ x_K = ½ ∫_0^ϰ (a² − a'²) + ½ ∫_0^ϰ (b² − b'²) + ½ (a(ϰ) (v₁(ϰ) · P⁺) + P₁/2)
  + ½ (b(ϰ) (v₂(ϰ) · V) − a(0) (v₁(0) · V))`. -/
theorem integral_xK_kappa :
    ∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK K h =
      (1 / 2) * (∫ t in (0 : ℝ)..κ, (dataA K θ t ^ 2 - deriv (dataA K θ) t ^ 2)) +
      (1 / 2) * (∫ t in (0 : ℝ)..κ, (dataB K t ^ 2 - deriv (dataB K) t ^ 2)) +
      (1 / 2) * (dataA K θ κ * (PplusK K θ κ 0 * cos (θ + κ) + PplusK K θ κ 1 * sin (θ + κ)) +
        PplusK K θ κ 0 / 2) +
      (1 / 2) * (dataB K κ * (tipK K θ κ 0 * cos κ + tipK K θ κ 1 * sin κ) -
        dataA K θ 0 * (tipK K θ κ 0 * cos θ + tipK K θ κ 1 * sin θ)) := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hI := hK.isCapII h1 hθ hκ1.le
  have hs := Crossings.sinθ_pos h0 h1
  have hc := SupportII.cos_neg' h0 h1
  have hxK := SupportII.integral_xK h0 h1 hI hK.fullHeight
  rw [integral_split hκ0 hκ1 (lipI_dataA h0 h1 hκ0 hκ1 hK),
    integral_split hκ0 hκ1 (lipI_dataB h0 h1 hκ0 hκ1 hK)] at hxK
  have hPe := PplusK_e1 (K := K) h0 hκ0 hκ1
  have hV1 := tipK_e1 (K := K) h0 hκ0 hκ1
  have hV2 := tipK_e2 (K := K) h0 hκ0 hκ1
  set P := PplusK K θ κ
  set V := tipK K θ κ
  have hA := integral_vertex (φ := θ) (p := P 0) (q := P 1) hκ1.le (g := dataA K θ)
    fun t ht => by rw [dataA_eq_PplusK h0 h1 hκ0 hκ1 hK ht, inner_e1']
  have hB := integral_vertex (φ := 0) (p := V 0) (q := V 1) hκ1.le (g := dataB K)
    fun t ht => by rw [dataB_eq_tipK h0 h1 hκ0 hκ1 hK ht, inner_e2', zero_add]
  have hBg : dataB K (π - θ) = V 0 * sin θ + V 1 * cos θ := by
    rw [dataB_eq_tipK h0 h1 hκ0 hκ1 hK ⟨hκ1.le, le_rfl⟩, inner_e2', sin_pi_sub, cos_pi_sub]
    ring
  rw [inner_e1', add_zero] at hV1
  rw [inner_e1'] at hPe
  rw [inner_e2'] at hV2
  have hgap : SupportII.gapV θ (dataA K θ 0) (dataB K (π - θ)) =
      sin θ * cos θ * (V 1 ^ 2 - V 0 ^ 2) := by
    have hc' := hc.ne
    have hs' := hs.ne'
    rw [SupportII.gapV, ← hV1, hBg]
    field_simp
    ring
  rw [hxK, hA, hB, hgap, zero_add, zero_add, show θ + (π - θ) = π by ring, sin_pi, cos_pi,
    sin_pi_sub, cos_pi_sub, ← hV1, ← hV2, ← hPe]
  have hP1 : P 1 = 1 / 2 := by simp [P, PplusK]
  linear_combination (P 0 / 2) * hP1

end Area

end PartialQ

end AngledSofa.Obtuse
