import SofaProof.Acute.Setup
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

namespace AngledSofa.Wind

open Real Set Sofa Filter Topology Classical
open scoped RealInnerProductSpace

/-! ## Complex coordinates -/

/-- The point `w ∈ ℝ²` as the complex number `w₁ + i w₂`. -/
def toC (w : ℝ²) : ℂ := ⟨w 0, w 1⟩

@[simp] theorem toC_re (w : ℝ²) : (toC w).re = w 0 := rfl
@[simp] theorem toC_im (w : ℝ²) : (toC w).im = w 1 := rfl

theorem norm_eq_sqrt (w : ℝ²) : ‖w‖ = √(w 0 ^ 2 + w 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [sq_abs]

theorem norm_toC (w : ℝ²) : ‖toC w‖ = ‖w‖ := by
  rw [Complex.norm_def, norm_eq_sqrt, Complex.normSq_apply]; simp [sq]

theorem toC_injective : Function.Injective toC := by
  intro x y h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [toC_re, toC_im] at h0 h1
  ext i; fin_cases i <;> assumption

theorem toC_eq_zero {w : ℝ²} : toC w = 0 ↔ w = 0 := by
  constructor
  · intro h; apply toC_injective; rw [h]; apply Complex.ext <;> simp [toC]
  · intro h; subst h; apply Complex.ext <;> simp [toC]

theorem continuous_toC : Continuous toC := by
  have h0 : Continuous fun w : ℝ² => w 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun w : ℝ² => w 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)

/-- A vector is its norm times the unit vector at its complex argument. -/
theorem eq_norm_smul_u_arg (w : ℝ²) : w = ‖w‖ • u (Complex.arg (toC w)) := by
  have h0 := Complex.norm_mul_cos_arg (toC w)
  have h1 := Complex.norm_mul_sin_arg (toC w)
  rw [norm_toC] at h0 h1
  ext i; fin_cases i
  · simp [u, h0]
  · simp [u, h1]

/-- Equal unit vectors have angles differing by a multiple of `2π`. -/
theorem exists_int_of_u_eq {x y : ℝ} (h : u x = u y) : ∃ k : ℤ, x = y + 2 * π * k := by
  have hc : cos x = cos y := by simpa [u] using congrArg (fun w : ℝ² => w 0) h
  have hs : sin x = sin y := by simpa [u] using congrArg (fun w : ℝ² => w 1) h
  have he : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

theorem u_eq_of_smul_eq {w : ℝ²} (hw : w ≠ 0) {x y : ℝ} (hx : w = ‖w‖ • u x)
    (hy : w = ‖w‖ • u y) : u x = u y := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have := hx.symm.trans hy
  exact smul_right_injective _ hn this

/-! ## Integer-valued continuous functions -/

theorem eq_of_int_valued {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn h (Icc a b))
    (hi : ∀ t ∈ Icc a b, ∃ n : ℤ, h t = n) : h b = h a := by
  obtain ⟨m, hm⟩ := hi a ⟨le_rfl, hab⟩
  obtain ⟨n, hn⟩ := hi b ⟨hab, le_rfl⟩
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exfalso
    have hmem : (m : ℝ) + 1 / 2 ∈ Icc (h a) (h b) := by
      rw [hm, hn]
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      constructor <;> linarith
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc hab hc hmem
    obtain ⟨k, hk⟩ := hi t ht
    rw [hk] at htv
    have h1 : (m : ℝ) < k := by linarith
    have h2 : (k : ℝ) < m + 1 := by linarith
    have h1' : m < k := by exact_mod_cast h1
    have h2' : k < m + 1 := by exact_mod_cast h2
    omega
  · rw [hm, hn, hmn]
  · exfalso
    have hmem : (n : ℝ) + 1 / 2 ∈ Icc (h b) (h a) := by
      rw [hm, hn]
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn
      constructor <;> linarith
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' hab hc hmem
    obtain ⟨k, hk⟩ := hi t ht
    rw [hk] at htv
    have h1 : (n : ℝ) < k := by linarith
    have h2 : (k : ℝ) < n + 1 := by linarith
    have h1' : n < k := by exact_mod_cast h1
    have h2' : k < n + 1 := by exact_mod_cast h2
    omega

/-! ## Angle lifts -/

/-- `φ` is a continuous lift of the angle of `f` on `[a, b]`: `f(t) = |f(t)| u(φ(t))`. -/
def IsArgLift (f : ℝ → ℝ²) (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Icc a b) ∧ ∀ t ∈ Icc a b, f t = ‖f t‖ • u (φ t)

/-- The variation `φ(b) − φ(a)` of a continuous lift of the angle of `f` on `[a, b]` (the total
change of the argument; `0` if no lift exists). -/
def angleVar (f : ℝ → ℝ²) (a b : ℝ) : ℝ :=
  if h : ∃ φ, IsArgLift f a b φ then h.choose b - h.choose a else 0

theorem IsArgLift.mono {f : ℝ → ℝ²} {a b c d : ℝ} {φ : ℝ → ℝ} (h : IsArgLift f a b φ)
    (hc : a ≤ c) (hd : d ≤ b) : IsArgLift f c d φ :=
  ⟨h.1.mono (Icc_subset_Icc hc hd), fun t ht => h.2 t ⟨hc.trans ht.1, ht.2.trans hd⟩⟩

/-- Two lifts have the same variation. -/
theorem IsArgLift.var_eq {f : ℝ → ℝ²} {a b : ℝ} {φ ψ : ℝ → ℝ} (hab : a ≤ b)
    (h0 : ∀ t ∈ Icc a b, f t ≠ 0) (hφ : IsArgLift f a b φ) (hψ : IsArgLift f a b ψ) :
    φ b - φ a = ψ b - ψ a := by
  have hk : ∀ t ∈ Icc a b, ∃ n : ℤ, (φ t - ψ t) / (2 * π) = n := by
    intro t ht
    obtain ⟨k, hk⟩ := exists_int_of_u_eq (u_eq_of_smul_eq (h0 t ht) (hφ.2 t ht) (hψ.2 t ht))
    refine ⟨k, ?_⟩
    rw [hk]; field_simp; ring
  have := eq_of_int_valued hab ((hφ.1.sub hψ.1).div_const _) hk
  have hpi : (2 * π) ≠ 0 := by positivity
  simp only [Pi.sub_apply] at this
  field_simp at this
  linarith

theorem angleVar_eq {f : ℝ → ℝ²} {a b : ℝ} {φ : ℝ → ℝ} (hab : a ≤ b)
    (h0 : ∀ t ∈ Icc a b, f t ≠ 0) (hφ : IsArgLift f a b φ) : angleVar f a b = φ b - φ a := by
  have hex : ∃ φ, IsArgLift f a b φ := ⟨φ, hφ⟩
  rw [angleVar, dif_pos hex]
  exact hex.choose_spec.var_eq hab h0 hφ

/-- **Existence of a continuous lift** of the angle, from the path lifting property of the
covering map `exp : ℂ → ℂ ∖ {0}`. -/
theorem exists_argLift {f : ℝ → ℝ²} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, f t ≠ 0) : ∃ φ, IsArgLift f a b φ := by
  set P : ℝ → Icc a b := projIcc a b hab
  have hg : Continuous fun t => toC (f (P t)) :=
    continuous_toC.comp (hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => (P t).2)
  have hg0 : ∀ t, toC (f (P t)) ≠ 0 := fun t h => h0 _ (P t).2 (toC_eq_zero.1 h)
  let γ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨toC (f (P (a + s * (b - a)))), hg0 _⟩,
      (hg.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))).subtype_mk _⟩
  obtain ⟨Γ, hΓ, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ (Complex.log (toC (f (P a))))
    (by
      apply Subtype.ext
      simp only [γ, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul, add_zero]
      rw [Complex.exp_log (hg0 a)])
  set σ : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one ((t - a) / (b - a))
  have hσc : Continuous σ := continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)
  refine ⟨fun t => (Γ (σ t)).im, ?_, ?_⟩
  · exact (Complex.continuous_im.comp (Γ.continuous.comp hσc)).continuousOn
  · intro t ht
    have hpt : a + (σ t : ℝ) * (b - a) = t := by
      rcases eq_or_lt_of_le hab with h | h
      · subst h; simp [σ]; linarith [ht.1, ht.2]
      · have hmem : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (by linarith [ht.1]) (by linarith)
          · rw [div_le_one (by linarith)]; linarith [ht.2]
        simp only [σ, projIcc_of_mem _ hmem]
        field_simp; ring
    have hPt : (P t : ℝ) = t := by simp [P, projIcc_of_mem _ ht]
    have hE := congrFun hΓ (σ t)
    simp only [Function.comp_apply, γ, ContinuousMap.coe_mk] at hE
    have hE' : Complex.exp (Γ (σ t)) = toC (f t) := by
      have := congrArg Subtype.val hE
      simp only at this
      rw [this, hpt, hPt]
    have hn : ‖f t‖ = Real.exp (Γ (σ t)).re := by
      rw [← norm_toC, ← hE', Complex.norm_exp]
    have hre := congrArg Complex.re hE'
    have him := congrArg Complex.im hE'
    rw [Complex.exp_re] at hre
    rw [Complex.exp_im] at him
    ext i; fin_cases i
    · simp only [toC_re] at hre; simp [u, hn, hre]
    · simp only [toC_im] at him; simp [u, hn, him]

/-- The variation is the difference of lifts, for any lift. -/
theorem angleVar_eq_of_exists {f : ℝ → ℝ²} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ φ, IsArgLift f a b φ ∧ angleVar f a b = φ b - φ a := by
  obtain ⟨φ, hφ⟩ := exists_argLift hab hf h0
  exact ⟨φ, hφ, angleVar_eq hab h0 hφ⟩

/-- Additivity of the variation. -/
theorem angleVar_add {f : ℝ → ℝ²} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a c)) (h0 : ∀ t ∈ Icc a c, f t ≠ 0) :
    angleVar f a c = angleVar f a b + angleVar f b c := by
  obtain ⟨φ, hφ⟩ := exists_argLift (hab.trans hbc) hf h0
  rw [angleVar_eq (hab.trans hbc) h0 hφ,
    angleVar_eq hab (fun t ht => h0 t ⟨ht.1, ht.2.trans hbc⟩) (hφ.mono le_rfl hbc),
    angleVar_eq hbc (fun t ht => h0 t ⟨hab.trans ht.1, ht.2⟩) (hφ.mono hab le_rfl)]
  ring

/-- The lift of `−f` is the lift of `f` plus `π`; the variations agree. -/
theorem IsArgLift.neg {f : ℝ → ℝ²} {a b : ℝ} {φ : ℝ → ℝ} (h : IsArgLift f a b φ) :
    IsArgLift (fun t => -f t) a b (fun t => φ t + π) := by
  refine ⟨h.1.add continuousOn_const, fun t ht => ?_⟩
  simp only [norm_neg, u_add_pi, smul_neg]
  rw [← h.2 t ht]

theorem angleVar_neg {f : ℝ → ℝ²} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, f t ≠ 0) : angleVar (fun t => -f t) a b = angleVar f a b := by
  obtain ⟨φ, hφ⟩ := exists_argLift hab hf h0
  rw [angleVar_eq hab h0 hφ, angleVar_eq hab (fun t ht => neg_ne_zero.2 (h0 t ht)) hφ.neg]
  ring

/-- Coordinates of `w` in the rotated frame `(u_ψ, v_ψ)`. -/
def frame (ψ : ℝ) (w : ℝ²) : ℝ² := !₂[⟪w, u ψ⟫, ⟪w, v ψ⟫]

theorem frame_u (ψ x : ℝ) : frame ψ (u x) = u (x - ψ) := by
  ext i; fin_cases i
  · simp [frame, inner_u_u_eq_cos]
  · simp [frame, inner_eq, u, v, sin_sub]; ring

theorem frame_smul (ψ c : ℝ) (w : ℝ²) : frame ψ (c • w) = c • frame ψ w := by
  ext i; fin_cases i <;> simp [frame, inner_smul_left]

theorem norm_frame (ψ : ℝ) (w : ℝ²) : ‖frame ψ w‖ = ‖w‖ := by
  rw [norm_eq_sqrt, norm_eq_sqrt]
  congr 1
  simp only [frame, vec_coord_zero, vec_coord_one, inner_eq, u_coord_zero, u_coord_one,
    v_coord_zero, v_coord_one]
  linear_combination (w 0 ^ 2 + w 1 ^ 2) * (cos_sq_add_sin_sq ψ)

theorem frame_eq_zero {ψ : ℝ} {w : ℝ²} : frame ψ w = 0 ↔ w = 0 := by
  rw [← norm_eq_zero, norm_frame, norm_eq_zero]

/-- **The rotating frame**: if `φ` lifts `f`, then `φ − ψ` lifts the frame coordinates of `f`. -/
theorem IsArgLift.frame {f : ℝ → ℝ²} {a b : ℝ} {φ ψ : ℝ → ℝ} (h : IsArgLift f a b φ)
    (hψ : ContinuousOn ψ (Icc a b)) :
    IsArgLift (fun t => frame (ψ t) (f t)) a b (fun t => φ t - ψ t) := by
  refine ⟨h.1.sub hψ, fun t ht => ?_⟩
  simp only [norm_frame]
  conv_lhs => rw [h.2 t ht]
  rw [frame_smul, frame_u]

/-- In the slit plane the principal argument is a lift. -/
theorem argLift_of_slit {f : ℝ → ℝ²} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hs : ∀ t ∈ Icc a b, toC (f t) ∈ Complex.slitPlane) :
    IsArgLift f a b (fun t => Complex.arg (toC (f t))) := by
  refine ⟨fun t ht => ?_, fun t _ => eq_norm_smul_u_arg _⟩
  have h1 : ContinuousWithinAt (fun t => toC (f t)) (Icc a b) t :=
    (continuous_toC.continuousAt (x := f t)).comp_continuousWithinAt (hf t ht)
  exact (Complex.continuousAt_arg (hs t ht)).comp_continuousWithinAt (f := fun t => toC (f t)) h1

theorem angleVar_of_slit {f : ℝ → ℝ²} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hs : ∀ t ∈ Icc a b, toC (f t) ∈ Complex.slitPlane) :
    angleVar f a b = Complex.arg (toC (f b)) - Complex.arg (toC (f a)) := by
  have h0 : ∀ t ∈ Icc a b, f t ≠ 0 := fun t ht h => by
    have := hs t ht; rw [h, toC_eq_zero.2 rfl] at this; exact Complex.zero_notMem_slitPlane this
  exact angleVar_eq hab h0 (argLift_of_slit hf hs)

/-- Reparametrization by an increasing affine map. -/
theorem angleVar_comp_affine {f : ℝ → ℝ²} {a b c k : ℝ} (hk : 0 < k) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc (c + k * a) (c + k * b)))
    (h0 : ∀ t ∈ Icc (c + k * a) (c + k * b), f t ≠ 0) :
    angleVar (fun s => f (c + k * s)) a b = angleVar f (c + k * a) (c + k * b) := by
  have hab' : c + k * a ≤ c + k * b := by nlinarith
  obtain ⟨φ, hφ⟩ := exists_argLift hab' hf h0
  have hmem : ∀ s ∈ Icc a b, c + k * s ∈ Icc (c + k * a) (c + k * b) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hl : IsArgLift (fun s => f (c + k * s)) a b (fun s => φ (c + k * s)) :=
    ⟨hφ.1.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hmem,
      fun s hs => hφ.2 _ (hmem s hs)⟩
  rw [angleVar_eq hab (fun s hs => h0 _ (hmem s hs)) hl, angleVar_eq hab' h0 hφ]

end AngledSofa.Wind
