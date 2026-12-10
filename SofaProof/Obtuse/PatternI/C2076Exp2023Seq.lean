import SofaProof.Obtuse.PatternI.C2076Exp2023Pt
import SofaProof.Obtuse.PatternI.C2076Exp2023Poly
import SofaProof.Obtuse.PatternI.C2076Exp2023Conv

/-!
# Theorem 20.2.3(b): the approximating sequence

This file fixes the data of Theorem 20.2.3: polygon caps `K_i` on the meshes `Θ_{n_i}`,
`n_i = 2^{k_i+2}`, converging to the cap `K`. It proves two things for the node masses
`σ^exp_{K_i}({α(t)})` and `σ^exp_{K_i}({β(t)})`.

* The uniform a priori bound `O(δ_i)`. At the first node of the `α`-sides and the last node
  of the `β`-sides only one neighbor is a node. There the limit cap is grounded with
  `h_K(π/2) = 1`, so the endpoint `b*` of (20.5) is eventually negative (step E4).
* Nothing else: the pointwise limits are in `C2076Exp2023SeqPt.lean`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

/-- The data of Theorem 20.2.3 along a sequence. -/
structure SeqData (θ : ℝ) (K : Set ℝ²) (k : ℕ → ℕ) (Ks : ℕ → Set ℝ²) (εs : ℕ → ℝ) : Prop where
  h0 : π / 2 < θ
  h1 : θ ≤ θc
  hπ : θ < π
  mono : StrictMono k
  poly : ∀ i, IsPolyCapO θ (2 ^ (k i + 2)) (Ks i)
  lim : Tendsto (fun i => hausdorffDist (Ks i) K) atTop (𝓝 0)
  eps0 : ∀ i, 0 ≤ εs i
  fv : ∀ i, FirstVar204 θ (2 ^ (k i + 2)) (εs i) (Ks i)
  epslim : Tendsto εs atTop (𝓝 0)
  cap : IsCapI θ K
  grounded : IsGrounded K
  intN : ∀ i, (interior (Ks i)).Nonempty

variable {θ : ℝ} {K : Set ℝ²} {k : ℕ → ℕ} {Ks : ℕ → Set ℝ²} {εs : ℕ → ℝ}

/-- The mesh size `δ_i = θ/n_i`. -/
def dl (θ : ℝ) (k : ℕ → ℕ) (i : ℕ) : ℝ := θ / 2 ^ (k i + 2)

/-- The exposed length of the polygon side with normal `α(t_j)`. -/
def mA (θ : ℝ) (k : ℕ → ℕ) (Ks : ℕ → Set ℝ²) (i j : ℕ) : ℝ≥0∞ :=
  expLenN θ (2 ^ (k i + 2)) (Ks i) {al θ (node θ (2 ^ (k i + 2)) j)}

/-- The exposed length of the polygon side with normal `β(t_j)`. -/
def mB (θ : ℝ) (k : ℕ → ℕ) (Ks : ℕ → Set ℝ²) (i j : ℕ) : ℝ≥0∞ :=
  expLenN θ (2 ^ (k i + 2)) (Ks i) {be (node θ (2 ^ (k i + 2)) j)}

/-! ## Elementary facts -/

theorem inner_u_pi_div_two (p : ℝ²) : ⟪p, u (π / 2)⟫ = p 1 := by
  rw [inner_u_decomp, cos_pi_div_two, sin_pi_div_two]; ring

theorem abs_edgeMin_le {R : ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (t : ℝ) : |edgeMin K t| ≤ R := by
  have h := abs_real_inner_le_norm (vtxM K t) (v t)
  rw [inner_vtxM_v, norm_v, mul_one] at h
  exact h.trans (hR _ (vtxM_mem hK hne t))

theorem norm_wθ_le (hc : 0 < 1 + cos θ) (t : ℝ) : ‖wθ θ t‖ ≤ 2 / (1 + cos θ) := by
  rw [wθ, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc]
  have : ‖u (al θ t) + u (be t)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_u, norm_u]; norm_num
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- The a priori bound of the arm quantities. -/
def Abd (θ R : ℝ) : ℝ := R + (2 * R / sin θ + 2 / (1 + cos θ))

section Bounds

variable (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
  (hR : ∀ p ∈ K, ‖p‖ ≤ R)
include hs hc hK hne hR

theorem norm_innerC_le (t : ℝ) :
    ‖innerC θ K t‖ ≤ 2 * R / sin θ + 2 / (1 + cos θ) :=
  (norm_sub_le _ _).trans (add_le_add (norm_outerC_le hs hK hne hR t) (norm_wθ_le hc t))

theorem abs_inner_innerC_le (t φ : ℝ) :
    |⟪innerC θ K t, v φ⟫| ≤ 2 * R / sin θ + 2 / (1 + cos θ) :=
  (Acute.abs_inner_v_le _ _).trans (norm_innerC_le hs hc hK hne hR t)

theorem abs_sGr_le (t : ℝ) : |sGr θ K t| ≤ Abd θ R :=
  (abs_sub _ _).trans (add_le_add (abs_edgeMax_le hK hne hR _)
    (abs_inner_innerC_le hs hc hK hne hR t _))

theorem abs_sGl_le (t : ℝ) : |sGl θ K t| ≤ Abd θ R :=
  (abs_sub _ _).trans (add_le_add (abs_edgeMin_le hK hne hR _)
    (abs_inner_innerC_le hs hc hK hne hR t _))

theorem abs_sFr_le (t : ℝ) : |sFr θ K t| ≤ Abd θ R := by
  refine (abs_sub _ _).trans ?_
  rw [Abd, add_comm R]
  exact add_le_add (abs_inner_innerC_le hs hc hK hne hR t _) (abs_edgeMax_le hK hne hR _)

theorem abs_sFl_le (t : ℝ) : |sFl θ K t| ≤ Abd θ R := by
  refine (abs_sub _ _).trans ?_
  rw [Abd, add_comm R]
  exact add_le_add (abs_inner_innerC_le hs hc hK hne hR t _) (abs_edgeMin_le hK hne hR _)

end Bounds

/-- A grounded cap has `h_K(-π/2) = 0`. -/
theorem supportFn_neg_pi_div_two (hK : IsCapI θ K) (hg : IsGrounded K) :
    supportFn K (-(π / 2)) = 0 := by
  obtain ⟨p, hp, hp1⟩ := hg
  obtain ⟨p', hp', hq⟩ := exists_supportFn_eq hK.isCompact hK.nonempty (-(π / 2))
  have h1 := le_supportFn hK.isCompact hp (-(π / 2))
  rw [inner_u_neg_pi_div_two, hp1, neg_zero] at h1
  rw [inner_u_neg_pi_div_two] at hq
  have h2 := (hK.subset hp').1
  linarith

theorem supportFn_three_pi_div_two (hK : IsCapI θ K) (hg : IsGrounded K) :
    supportFn K (3 * π / 2) = 0 := by
  have : u (3 * π / 2) = u (-(π / 2)) := by
    rw [show 3 * π / 2 = -(π / 2) + 2 * π by ring]
    simp [u, cos_add_two_pi, sin_add_two_pi]
  rw [show supportFn K (3 * π / 2) = supportFn K (-(π / 2)) by
    unfold supportFn proj; simp only [this]]
  exact supportFn_neg_pi_div_two hK hg

theorem cornerH_zero (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (hK : IsCapI θ K) :
    cornerH θ K 0 = 0 := by
  have h := inner_innerC_u_be hs hc K 0
  rw [show be 0 = π / 2 by simp [be], inner_u_pi_div_two, hK.supp_top, sub_self] at h
  exact h

theorem cornerH_theta (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (hK : IsCapI θ K) :
    cornerH θ K θ = 0 := by
  have h := inner_innerC_u_al hs hc K θ
  rw [show al θ θ = π / 2 by simp [al], inner_u_pi_div_two, hK.supp_top, sub_self] at h
  exact h

theorem sFr_le_sFl (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    sFr θ K t ≤ sFl θ K t := by
  have := sFr_sub_sFl θ K t
  have := edgeLength_nonneg hK hne (al θ t)
  linarith

theorem sGl_le_sGr (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    sGl θ K t ≤ sGr θ K t := by
  have := sGr_sub_sGl θ K t
  have := edgeLength_nonneg hK hne (be t)
  linarith

theorem node_pow_eq (θ : ℝ) (m j : ℕ) : node θ (2 ^ m) j = j * (θ / 2 ^ m) := by
  rw [node_eq]; push_cast; ring

theorem node_pow_succ (θ : ℝ) (m j : ℕ) :
    node θ (2 ^ m) j + θ / 2 ^ m = node θ (2 ^ m) (j + 1) := by
  rw [node_pow_eq, node_pow_eq]; push_cast; ring

theorem node_pow_pred (θ : ℝ) (m j : ℕ) (hj : 1 ≤ j) :
    node θ (2 ^ m) j - θ / 2 ^ m = node θ (2 ^ m) (j - 1) := by
  rw [node_pow_eq, node_pow_eq, Nat.cast_sub hj]; push_cast; ring

theorem node_pow_last (θ : ℝ) (m : ℕ) : node θ (2 ^ m) (2 ^ m - 1) = θ - θ / 2 ^ m := by
  rw [node_pow_eq, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
  have : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp
  push_cast
  ring

namespace SeqData

variable (hS : SeqData θ K k Ks εs)
include hS

theorem θpos : 0 < θ := by linarith [hS.h0, pi_pos]

theorem sin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hS.θpos hS.hπ

theorem one_add_cos_pos : 0 < 1 + cos θ :=
  lt_of_le_of_ne (by linarith [neg_one_le_cos θ])
    (one_add_cos_ne_zero' hS.h0 hS.hπ).symm

theorem cos_lt_zero : cos θ < 0 :=
  cos_neg_of_pi_div_two_lt_of_lt hS.h0 (by linarith [pi_pos, hS.hπ])

theorem compact (i : ℕ) : IsCompact (Ks i) := (hS.poly i).1.isCompact

theorem nonempty (i : ℕ) : (Ks i).Nonempty := (hS.poly i).1.nonempty

theorem dl_pos (i : ℕ) : 0 < dl θ k i := div_pos hS.θpos (by positivity)

omit hS in
theorem four_le (i : ℕ) : 4 ≤ 2 ^ (k i + 2) := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (k i + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem tendsto_dl : Tendsto (dl θ k) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hS.dl_pos⟩
  have hk : Tendsto (fun i => k i + 2) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right _ _) hS.mono.tendsto_atTop
  have hp : Tendsto (fun i => (2 : ℝ) ^ (k i + 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hk
  exact tendsto_const_nhds.div_atTop hp

theorem tendsto_dl' : Tendsto (dl θ k) atTop (𝓝 0) :=
  tendsto_zero_of_right hS.tendsto_dl

/-- The eventual smallness conditions on `δ_i` and `ε_i`. -/
theorem eventually_small : ∀ᶠ i in atTop,
    dl θ k i ≤ 1 ∧ sin θ / 2 ≤ sin (θ + dl θ k i) ∧ sin θ / 2 ≤ sin (θ - dl θ k i) ∧
      0 < sin (dl θ k i) ∧ εs i ≤ 1 := by
  have hs := hS.sin_pos
  have h1 : Tendsto (fun i => sin (θ + dl θ k i)) atTop (𝓝 (sin θ)) := by
    have := (continuous_sin.tendsto (θ + 0)).comp (hS.tendsto_dl'.const_add θ)
    rwa [add_zero] at this
  have h2 : Tendsto (fun i => sin (θ - dl θ k i)) atTop (𝓝 (sin θ)) := by
    have := (continuous_sin.tendsto (θ - 0)).comp (hS.tendsto_dl'.const_sub θ)
    rwa [sub_zero] at this
  filter_upwards [hS.tendsto_dl'.eventually (ge_mem_nhds one_pos),
    h1.eventually (le_mem_nhds (half_lt_self hs)), h2.eventually (le_mem_nhds (half_lt_self hs)),
    hS.epslim.eventually (ge_mem_nhds one_pos)] with i e1 e2 e3 e5
  refine ⟨e1, e2, e3, sin_pos_of_pos_of_lt_pi (hS.dl_pos i) (by linarith [pi_gt_three]), e5⟩

/-- The sets are eventually in a common ball (with a nonnegative radius). -/
theorem exists_radius : ∃ R, 0 ≤ R ∧ (∀ p ∈ K, ‖p‖ ≤ R) ∧
    ∀ᶠ i in atTop, ∀ p ∈ Ks i, ‖p‖ ≤ R := by
  obtain ⟨R, hR, hev⟩ := eventually_norm_le hS.compact hS.nonempty hS.cap.isCompact
    hS.cap.nonempty hS.lim
  obtain ⟨p, hp⟩ := hS.cap.nonempty
  exact ⟨R, (norm_nonneg p).trans (hR p hp), hR, hev⟩

/-! ## Step E4: the end nodes -/

/-- **Step E4** for the `α`-sides: at the first node, `b* = sF_r + T` is eventually negative,
because the lower end of the first side is a lowest point of `K_i` and `K` is grounded. -/
theorem e4A : ∀ᶠ i in atTop, bsA θ (Ks i) (dl θ k i) (dl θ k i) ≤ 0 := by
  have hs := hS.sin_pos
  have hc := hS.one_add_cos_pos
  have hαl : Tendsto (fun i => al θ (dl θ k i)) atTop (𝓝 (al θ 0)) :=
    tendsto_al' hS.tendsto_dl'
  -- The identity `sF_l cos α = sin α + q₂ + h(-π/2)`.
  have hid : ∀ i, sFl θ (Ks i) (dl θ k i) * cos (al θ (dl θ k i)) =
      sin (al θ (dl θ k i)) + cornerH θ (Ks i) (dl θ k i) + supportFn (Ks i) (-(π / 2)) := by
    intro i
    have hn2 : 1 < 2 ^ (k i + 2) := by have := four_le (k := k) i; omega
    have hlow := vtxM_first_lowest hS.θpos hS.hπ hn2 (hS.poly i) (hS.intN i)
    rw [show node θ (2 ^ (k i + 2)) 1 = dl θ k i by rw [node_pow_eq]; simp [dl]] at hlow
    have hqa := inner_innerC_u_al hs.ne' hc.ne' (Ks i) (dl θ k i)
    have hpa := inner_vtxM_u (Ks i) (al θ (dl θ k i))
    have hpv := inner_vtxM_v (Ks i) (al θ (dl θ k i))
    have dq := inner_u_decomp_at (innerC θ (Ks i) (dl θ k i)) (-(π / 2)) (al θ (dl θ k i))
    have dp := inner_u_decomp_at (vtxM (Ks i) (al θ (dl θ k i))) (-(π / 2)) (al θ (dl θ k i))
    have c1 : cos (-(π / 2) - al θ (dl θ k i)) = -sin (al θ (dl θ k i)) := by
      rw [show -(π / 2) - al θ (dl θ k i) = -(al θ (dl θ k i) + π / 2) by ring, Real.cos_neg,
        cos_add_pi_div_two]
    have c2 : sin (-(π / 2) - al θ (dl θ k i)) = -cos (al θ (dl θ k i)) := by
      rw [show -(π / 2) - al θ (dl θ k i) = -(al θ (dl θ k i) + π / 2) by ring, Real.sin_neg,
        sin_add_pi_div_two]
    rw [c1, c2] at dq dp
    rw [inner_u_neg_pi_div_two] at dq
    rw [hlow, hpa, hpv] at dp
    rw [hqa] at dq
    unfold sFl cornerH
    linear_combination dq - dp
  have hq0 : Tendsto (fun i => cornerH θ (Ks i) (dl θ k i)) atTop (𝓝 0) := by
    have := tendsto_cornerH (θ := θ) hS.compact hS.nonempty hS.cap.isCompact hS.cap.nonempty
      hS.lim hS.tendsto_dl'
    rwa [cornerH_zero hs.ne' hc.ne' hS.cap] at this
  have hh0 : Tendsto (fun i => supportFn (Ks i) (-(π / 2))) atTop (𝓝 0) := by
    have := tendsto_supportFn_moving hS.compact hS.nonempty hS.cap.isCompact hS.cap.nonempty
      hS.lim (tendsto_const_nhds (x := -(π / 2)))
    rwa [supportFn_neg_pi_div_two hS.cap hS.grounded] at this
  have hsin : Tendsto (fun i => sin (al θ (dl θ k i))) atTop (𝓝 (cos θ)) := by
    have := (continuous_sin.tendsto _).comp hαl
    rwa [show al θ 0 = π / 2 - θ by simp [al], sin_pi_div_two_sub] at this
  have hcos : Tendsto (fun i => cos (al θ (dl θ k i))) atTop (𝓝 (sin θ)) := by
    have := (continuous_cos.tendsto _).comp hαl
    rwa [show al θ 0 = π / 2 - θ by simp [al], cos_pi_div_two_sub] at this
  have hF : Tendsto (fun i => sFl θ (Ks i) (dl θ k i)) atTop (𝓝 (cos θ / sin θ)) := by
    have h := ((hsin.add hq0).add hh0).div hcos hs.ne'
    rw [add_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hcos.eventually (lt_mem_nhds hs)] with i hi
    simp only [Pi.div_apply]
    rw [← hid i]; field_simp
  have hT := hF.add (tendsto_tanH hS.tendsto_dl)
  rw [add_zero] at hT
  have hneg : cos θ / sin θ < 0 := div_neg_of_neg_of_pos hS.cos_lt_zero hs
  filter_upwards [hT.eventually (gt_mem_nhds hneg)] with i hi
  have := sFr_le_sFl (θ := θ) (hS.compact i) (hS.nonempty i) (dl θ k i)
  unfold bsA
  linarith

/-- **Step E4** for the `β`-sides: at the last node, `b*_β = sG_l + T` is eventually
negative. -/
theorem e4B : ∀ᶠ i in atTop, bsB θ (Ks i) (θ - dl θ k i) (dl θ k i) ≤ 0 := by
  have hs := hS.sin_pos
  have hc := hS.one_add_cos_pos
  have htl : Tendsto (fun i => θ - dl θ k i) atTop (𝓝 θ) := by
    have := hS.tendsto_dl'.const_sub θ
    rwa [sub_zero] at this
  have hβl : Tendsto (fun i => be (θ - dl θ k i)) atTop (𝓝 (be θ)) := tendsto_be' htl
  have hid : ∀ i, -(sGr θ (Ks i) (θ - dl θ k i) * cos (be (θ - dl θ k i))) =
      sin (be (θ - dl θ k i)) + cornerH θ (Ks i) (θ - dl θ k i) +
        supportFn (Ks i) (3 * π / 2) := by
    intro i
    have hn2 : 1 < 2 ^ (k i + 2) := by have := four_le (k := k) i; omega
    have hlow := vtxP_last_lowest hS.θpos hS.hπ hn2 (hS.poly i) (hS.intN i)
    rw [node_pow_last] at hlow
    have hqb := inner_innerC_u_be hs.ne' hc.ne' (Ks i) (θ - dl θ k i)
    have hpb := inner_vtxP_u (Ks i) (be (θ - dl θ k i))
    have hpv := inner_vtxP_v (Ks i) (be (θ - dl θ k i))
    have dq := inner_u_decomp_at (innerC θ (Ks i) (θ - dl θ k i)) (3 * π / 2) (be (θ - dl θ k i))
    have dp := inner_u_decomp_at (vtxP (Ks i) (be (θ - dl θ k i))) (3 * π / 2)
      (be (θ - dl θ k i))
    have c1 : cos (3 * π / 2 - be (θ - dl θ k i)) = -sin (be (θ - dl θ k i)) := by
      rw [show 3 * π / 2 - be (θ - dl θ k i) = (π / 2 - be (θ - dl θ k i)) + π by ring,
        cos_add_pi, cos_pi_div_two_sub]
    have c2 : sin (3 * π / 2 - be (θ - dl θ k i)) = -cos (be (θ - dl θ k i)) := by
      rw [show 3 * π / 2 - be (θ - dl θ k i) = (π / 2 - be (θ - dl θ k i)) + π by ring,
        sin_add_pi, sin_pi_div_two_sub]
    rw [c1, c2] at dq dp
    rw [inner_u_three_pi_div_two] at dq
    rw [show θ / 2 ^ (k i + 2) = dl θ k i from rfl] at hlow
    rw [hlow, hpb, hpv] at dp
    rw [hqb] at dq
    unfold sGr cornerH
    linear_combination dq - dp
  have hq0 : Tendsto (fun i => cornerH θ (Ks i) (θ - dl θ k i)) atTop (𝓝 0) := by
    have := tendsto_cornerH (θ := θ) hS.compact hS.nonempty hS.cap.isCompact hS.cap.nonempty
      hS.lim htl
    rwa [cornerH_theta hs.ne' hc.ne' hS.cap] at this
  have hh0 : Tendsto (fun i => supportFn (Ks i) (3 * π / 2)) atTop (𝓝 0) := by
    have := tendsto_supportFn_moving hS.compact hS.nonempty hS.cap.isCompact hS.cap.nonempty
      hS.lim (tendsto_const_nhds (x := 3 * π / 2))
    rwa [supportFn_three_pi_div_two hS.cap hS.grounded] at this
  have hsin : Tendsto (fun i => sin (be (θ - dl θ k i))) atTop (𝓝 (cos θ)) := by
    have := (continuous_sin.tendsto _).comp hβl
    rwa [show be θ = θ + π / 2 by simp [be], sin_add_pi_div_two] at this
  have hcos : Tendsto (fun i => -cos (be (θ - dl θ k i))) atTop (𝓝 (sin θ)) := by
    have := ((continuous_cos.tendsto _).comp hβl).neg
    rwa [show be θ = θ + π / 2 by simp [be], cos_add_pi_div_two, neg_neg] at this
  have hG : Tendsto (fun i => sGr θ (Ks i) (θ - dl θ k i)) atTop (𝓝 (cos θ / sin θ)) := by
    have h := ((hsin.add hq0).add hh0).div hcos hs.ne'
    rw [add_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hcos.eventually (lt_mem_nhds hs)] with i hi
    simp only [Pi.div_apply]
    rw [← hid i]
    have : cos (be (θ - dl θ k i)) ≠ 0 := by linarith
    field_simp
  have hT := hG.add (tendsto_tanH hS.tendsto_dl)
  rw [add_zero] at hT
  have hneg : cos θ / sin θ < 0 := div_neg_of_neg_of_pos hS.cos_lt_zero hs
  filter_upwards [hT.eventually (gt_mem_nhds hneg)] with i hi
  have := sGl_le_sGr (θ := θ) (hS.compact i) (hS.nonempty i) (θ - dl θ k i)
  unfold bsB
  linarith

end SeqData

end AngledSofa.Obtuse.PatternI.C2076.E2023
