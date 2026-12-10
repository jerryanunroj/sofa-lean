import SofaProof.Obtuse.Relaxed
import SofaProof.Teardrop.Main

/-!
# Pattern II: the frame (Section 17.1)

The centered strip `H = {|z₂| ≤ 1/2}`, the normals `e₁(t) = u_{π/2−γ+t}` and
`e₂(t) = u_{t−π/2}` for `t ∈ [0, γ]`, `γ = π − θ`, the outer-corner offset
`w = (e₁ + e₂)/(1 + c)` and the hallway `L(t, q)` with inner corner `q` (Section 17.1).

## Main results

* `mem_hallAt_iff_LII`: with `t' = t + θ − π`, the hallway `hallAt θ t' y` of the spec frame
  is `L(t, q) + (0, 1/2)` with `q = y − (0, 1/2) − w(t)` (proof of Lemma 17.1.1).
* `mem_classII_iff`: **Lemma 17.1.1**.
* `placedTeardrop_mem_classII`: the translate `T_θ + (0, 1/2)` lies in `S_II`
  (Lemma 16.6.1(b)); hence `T(θ) ≤ µ*_II(θ)` (`tear_le_muII`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-! ## The frame -/

/-- `e₁(t) = u_{π/2 − γ + t}` with `γ = π − θ` (Section 17.1). -/
def e1 (θ t : ℝ) : ℝ² := u (π / 2 - (π - θ) + t)

/-- `e₂(t) = u_{t − π/2}` (Section 17.1). -/
def e2 (t : ℝ) : ℝ² := u (t - π / 2)

/-- The centered strip `H = {z : |z₂| ≤ 1/2}` (Section 17.1). -/
def Hc : Set ℝ² := {z | -(1 / 2) ≤ z 1 ∧ z 1 ≤ 1 / 2}

/-- The vertical offset `(0, 1/2)` between the strip `P` of the specification and `H`. -/
def cH : ℝ² := !₂[0, 1 / 2]

/-- The outer-corner offset `w = (e₁ + e₂)/(1 + c)`, `c = e₁ · e₂ = cos θ` (Section 17.1). -/
def wII (θ t : ℝ) : ℝ² := (1 + cos θ)⁻¹ • (e1 θ t + e2 t)

/-- The open wedge `W(t, q)` (Section 17.1). -/
def WII (θ t : ℝ) (q : ℝ²) : Set ℝ² := {z | ⟪z - q, e1 θ t⟫ < 0 ∧ ⟪z - q, e2 t⟫ < 0}

/-- The hallway `L(t, q)` with inner corner `q` and outer normals `e₁, e₂` (Section 17.1). -/
def LII (θ t : ℝ) (q : ℝ²) : Set ℝ² :=
  {z | ⟪z - q, e1 θ t⟫ ≤ 1 ∧ ⟪z - q, e2 t⟫ ≤ 1} \ WII θ t q

theorem e1_eq_u_be (θ t : ℝ) : e1 θ t = u (be (t + θ - π)) := by
  unfold e1 be; congr 1; ring

theorem e2_eq_u_al (θ t : ℝ) : e2 t = u (al θ (t + θ - π)) := by
  unfold e2 al; congr 1; ring

@[simp] theorem e1_zero (θ t : ℝ) : e1 θ t 0 = sin (θ + t) := by
  rw [e1, u_coord_zero, show π / 2 - (π - θ) + t = θ + t - π / 2 by ring, cos_sub_pi_div_two]

@[simp] theorem e1_one (θ t : ℝ) : e1 θ t 1 = -cos (θ + t) := by
  rw [e1, u_coord_one, show π / 2 - (π - θ) + t = θ + t - π / 2 by ring, sin_sub_pi_div_two]

@[simp] theorem e2_zero (t : ℝ) : e2 t 0 = sin t := by
  rw [e2, u_coord_zero, cos_sub_pi_div_two]

@[simp] theorem e2_one (t : ℝ) : e2 t 1 = -cos t := by
  rw [e2, u_coord_one, sin_sub_pi_div_two]

theorem inner_e1_self (θ t : ℝ) : ⟪e1 θ t, e1 θ t⟫ = 1 := inner_u_u _

theorem inner_e2_self (t : ℝ) : ⟪e2 t, e2 t⟫ = 1 := inner_u_u _

/-- `e₁ · e₂ = c = cos θ` ((17.1)). -/
theorem inner_e1_e2 (θ t : ℝ) : ⟪e1 θ t, e2 t⟫ = cos θ := by
  rw [e1, e2, inner_u_u_eq_cos]; congr 1; ring

theorem inner_e2_e1 (θ t : ℝ) : ⟪e2 t, e1 θ t⟫ = cos θ := by
  rw [real_inner_comm, inner_e1_e2]

theorem one_add_cos_pos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π) : 0 < 1 + cos θ := by
  have := cos_lt_cos_of_nonneg_of_le_pi h0 le_rfl h1
  rw [cos_pi] at this
  linarith

/-- `e₁ · w = 1` (Section 17.1). -/
theorem inner_wII_e1 {θ : ℝ} (hc : 1 + cos θ ≠ 0) (t : ℝ) : ⟪wII θ t, e1 θ t⟫ = 1 := by
  rw [wII, real_inner_smul_left, inner_add_left, inner_e1_self, inner_e2_e1, add_comm]
  exact inv_mul_cancel₀ (by rwa [add_comm] at hc)

/-- `e₂ · w = 1` (Section 17.1). -/
theorem inner_wII_e2 {θ : ℝ} (hc : 1 + cos θ ≠ 0) (t : ℝ) : ⟪wII θ t, e2 t⟫ = 1 := by
  rw [wII, real_inner_smul_left, inner_add_left, inner_e2_self, inner_e1_e2, add_comm (cos θ)]
  exact inv_mul_cancel₀ hc

theorem mem_LII_iff {θ t : ℝ} {q z : ℝ²} :
    z ∈ LII θ t q ↔ ⟪z - q, e1 θ t⟫ ≤ 1 ∧ ⟪z - q, e2 t⟫ ≤ 1 ∧
      (0 ≤ ⟪z - q, e1 θ t⟫ ∨ 0 ≤ ⟪z - q, e2 t⟫) := by
  simp only [LII, WII, mem_sdiff, mem_ofPred_eq, not_and_or, not_lt]
  tauto

theorem mem_Hc_iff_mem_Hstrip (p : ℝ²) : p - cH ∈ Hc ↔ p ∈ Hstrip := by
  simp only [Hc, Hstrip, cH, mem_ofPred_eq, PiLp.sub_apply]
  have : (![(0 : ℝ), 1 / 2] : Fin 2 → ℝ) 1 = 1 / 2 := rfl
  rw [this]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## Lemma 17.1.1 -/

/-- The hallway turned by `t' = t + θ − π` with outer corner `y`, moved down by `(0, 1/2)`, is
`L(t, y − (0, 1/2) − w(t))` (proof of Lemma 17.1.1). -/
theorem mem_hallAt_iff_LII {θ : ℝ} (hc : 1 + cos θ ≠ 0) (t : ℝ) (p y : ℝ²) :
    p ∈ hallAt θ (t + θ - π) y ↔ p - cH ∈ LII θ t (y - cH - wII θ t) := by
  rw [mem_hallAt_iff_sub, mem_LII_iff, ← e1_eq_u_be, ← e2_eq_u_al]
  have key : p - cH - (y - cH - wII θ t) = (p - y) + wII θ t := by abel
  rw [key, inner_add_left, inner_add_left, inner_wII_e1 hc, inner_wII_e2 hc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h3 with h3 | h3
    · right; linarith
    · left; linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h3 with h3 | h3
    · right; linarith
    · left; linarith

theorem exists_subset_hallAt_iff_LII {θ : ℝ} (hc : 1 + cos θ ≠ 0) (t : ℝ) (S : Set ℝ²) :
    (∃ y, S ⊆ hallAt θ (t + θ - π) y) ↔ ∃ q, ∀ p ∈ S, p - cH ∈ LII θ t q := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y - cH - wII θ t, fun p hp => (mem_hallAt_iff_LII hc t p y).1 (hy hp)⟩
  · rintro ⟨q, hq⟩
    refine ⟨q + cH + wII θ t, fun p hp => (mem_hallAt_iff_LII hc t p _).2 ?_⟩
    have : q + cH + wII θ t - cH - wII θ t = q := by abel
    rw [this]
    exact hq p hp

/-- **Lemma 17.1.1.** A compact set `S` belongs to `S_II` if and only if `S₀ = S − (0, 1/2)`
lies in `H` and for every `t ∈ [0, γ]` there is a `q` with `S₀ ⊆ L(t, q)`. -/
theorem mem_classII_iff {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π) {S : Set ℝ²} :
    S ∈ classII θ ↔ IsCompact S ∧ (∀ p ∈ S, p - cH ∈ Hc) ∧
      ∀ t ∈ Icc 0 (π - θ), ∃ q, ∀ p ∈ S, p - cH ∈ LII θ t q := by
  have hc := (one_add_cos_pos h0 h1).ne'
  simp only [classII, relaxed, mem_ofPred_eq]
  refine and_congr Iff.rfl (and_congr ⟨fun h p hp => (mem_Hc_iff_mem_Hstrip p).2 (h hp),
    fun h p hp => (mem_Hc_iff_mem_Hstrip p).1 (h p hp)⟩ ⟨fun h t ht => ?_, fun h t' ht' => ?_⟩)
  · rw [← exists_subset_hallAt_iff_LII hc]
    exact h _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have := (exists_subset_hallAt_iff_LII hc (t' + π - θ) S).2
      (h _ ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
    rwa [show t' + π - θ + θ - π = t' by ring] at this

/-! ## The teardrop is of pattern II (Lemma 16.6.1(b)) -/

theorem inner_sub_e1_eq_W1 (θ t : ℝ) (z : ℝ²) :
    ⟪z - Teardrop.q θ t, e1 θ t⟫ = Teardrop.W1 θ t (z 0) (z 1) := by
  rw [inner_eq, Teardrop.q_eq]
  simp [Teardrop.W1]
  ring

theorem inner_sub_e2_eq_W2 (θ t : ℝ) (z : ℝ²) :
    ⟪z - Teardrop.q θ t, e2 t⟫ = Teardrop.W2 θ t (z 0) (z 1) := by
  rw [inner_eq, Teardrop.q_eq]
  simp [Teardrop.W2]
  ring

/-- The teardrop lies in `H` and in `L(t, q(t))` for every `t ∈ [0, γ]` (Theorem 14.1.3,
admissibility). -/
theorem teardrop_subset_LII {θ : ℝ} (h : Teardrop.Angle θ) {t : ℝ} (ht : t ∈ Icc 0 (π - θ))
    {z : ℝ²} (hz : z ∈ teardrop θ) : z ∈ Hc ∧ z ∈ LII θ t (Teardrop.q θ t) := by
  have hf := Teardrop.mem_fits.1 (h.teardrop_subset_fits ht hz)
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  refine ⟨⟨by linarith, f5⟩, ?_⟩
  rw [mem_LII_iff, inner_sub_e1_eq_W1, inner_sub_e2_eq_W2]
  refine ⟨f1, f2, ?_⟩
  rw [Teardrop.NQ_eq] at f3
  have hA := h.ρA_pos ht.1 ht.2
  have hC := h.ρC_pos ht.1 ht.2
  by_contra hcon
  simp only [not_or, not_le] at hcon
  nlinarith [mul_pos hA (neg_pos.2 hcon.1), mul_pos hC (neg_pos.2 hcon.2)]

/-- **Lemma 16.6.1(b)**: the translate `T_θ + (0, 1/2)` of the teardrop lies in `S_II`. -/
theorem placedTeardrop_mem_classII {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ < π) :
    placedTeardrop θ ∈ classII θ := by
  have h : Teardrop.Angle θ := ⟨h0, h1⟩
  have hpos : 0 ≤ θ := by linarith [pi_pos]
  have hsub : ∀ p ∈ placedTeardrop θ, p - cH ∈ teardrop θ := by
    rintro _ ⟨z, hz, rfl⟩
    have : z + !₂[0, 1 / 2] - cH = z := by rw [cH]; abel
    rw [this]; exact hz
  rw [mem_classII_iff hpos h1]
  refine ⟨(Teardrop.isCompact_teardrop θ).image (by fun_prop), fun p hp => ?_, fun t ht => ?_⟩
  · have ht : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, h.gamma_pos.le⟩
    exact (teardrop_subset_LII h ht (hsub p hp)).1
  · exact ⟨_, fun p hp => (teardrop_subset_LII h ht (hsub p hp)).2⟩

/-- Every horizontal translate of `T_θ + (0, 1/2)` lies in `S_II`. -/
theorem translate_teardrop_mem_classII {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ < π) (x₀ : ℝ) :
    (· + !₂[x₀, 1 / 2]) '' teardrop θ ∈ classII θ := by
  have hP := placedTeardrop_mem_classII h0 h1
  have heq : (· + !₂[x₀, 1 / 2]) '' teardrop θ = (· + !₂[x₀, 0]) '' placedTeardrop θ := by
    rw [placedTeardrop, image_image]
    congr 1
    funext z
    rw [add_assoc]
    congr 1
    ext i; fin_cases i <;> simp
  rw [heq]
  obtain ⟨hK, hP, hL⟩ := hP
  refine ⟨hK.image (by fun_prop), ?_, fun t ht => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have := hP hp
    simp only [Hstrip, mem_ofPred_eq, PiLp.add_apply] at this ⊢
    simpa using this
  · obtain ⟨y, hy⟩ := hL t ht
    refine ⟨y + !₂[x₀, 0], ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact translate_mem_hallAt hy _ ⟨p, hp, rfl⟩

/-- `T(θ) ≤ µ*_II(θ)` (Lemma 16.6.1(b) with Theorem 14.1.3). -/
theorem tear_le_muII {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ < π) :
    ENNReal.ofReal (Tarea θ) ≤ muII θ := by
  have hv : volume (placedTeardrop θ) = ENNReal.ofReal (Tarea θ) := by
    unfold placedTeardrop
    rw [volume_translate]
    exact Teardrop.obtuseBounds_tearArea' θ h0 h1
  exact hv.symm.le.trans (volume_le_muII (placedTeardrop_mem_classII h0 h1))

end AngledSofa.Obtuse
