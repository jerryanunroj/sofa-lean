import SofaProof.Paper.Ch19_P1932
import SofaProof.Teardrop.HullCompact

/-!
# Lemma 19.3.3 (the tail body of `G_θ`) with `B* = conv(E_B([T, θ]) ∪ {V_R})`

Let `π/2 < θ ≤ θ_c`, `K* = K_{G_θ}`, cuts `φ = φ_G`, `χ = θ − φ_G`, and `T = θ − ψ_G`. The paper
puts `B* = conv(E_B([T, θ]) ∪ {V_R})` and `D*` its mirror image (`BstarConv`, `DstarConv`).
The repository's reference triple uses the larger bodies `B_{K*} = Bcut θ φ K*` and
`D_{K*} = Dcut θ φ K*` (`Bstar`, `Dstar`, `S1931Main.lean`); here we state and prove Lemma 19.3.3
for the printed `B*`, `D*`.

## Main statements

* `lemma_19_3_3`: **Lemma 19.3.3** (a), (b), (c) with `B* = BstarConv θ`, `D* = DstarConv θ`.
* `dstarConv_eq_reflect`: `D*` is the mirror image of `B*` (the reflection `reflV c` in the axis
  `x = c` of the symmetric cap `K*`).
* General comparison lemmas: for compact `B' ⊆ B` with equal support values on a range of normals
  and with `v⁺_B` in `B'`, the vertices (`vtxP_eq_of_sub`, `vtxM_eq_of_sub`) and the arc
  functional `J(u_B^{a, b})` (`arcJ_eq_of_sub`) agree.

## Proof

(a) is `lem1933a_holds`; (b) is `Ch19P1932.lemma_19_3_3_b`. For (c), `B* ⊆ B_{K*}`: the tail
points lie in `B_{K*}` (`TailD.EB_mem_Bcut`), and so does `V_R = E_B(θ) + (ℓ, 0)` because
`u_α(r)` has first coordinate `sin(θ − r) ≥ 0` (the paper's horizontal comparison). On every normal
`−u_α(t)`, `t ∈ [φ, θ]`, the support value of `B_{K*}` is attained at the tail point
`E_B(max(t, T)) ∈ B*`, and for `t ∈ (φ, θ)` the vertex `v⁺_{B_{K*}}` is that tail point
(`TailD.vtxP_Bcut`), as is `Y_{B_{K*}} = q(φ) = E_B(T)`. Hence `B*` and `B_{K*}` have the same
walls, the same `Y_B` and the same arc `b_B` (the length measure on `(α(φ) + π, 3π/2)` is
determined by the support function and `v⁺` there, `sigmaK_Ioc`, `arcFn_sub`). The same holds for
`D*` and `D_{K*}`, so `(K*, B*, D*) ∈ L_θ` and `Q_θ(K*, B*, D*) = Q_θ(K*, B_{K*}, D_{K*}) = G(θ)`
(`refValue_holds`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19L1933

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open AngledSofa.Obtuse.PatternI.Ch19P1932
open AngledSofa.FiveSofa (aval bval InCap Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 Mid ED1 ED2 EB1 EB2
  aval_EB_self bval_ED_self aval_Q_self bval_Q_self)
open AngledSofa.Obtuse.PatternI.C2076 (VR VL floorR floorL)
open scoped RealInnerProductSpace

/-! ## Comparing a convex body with a larger one on a range of normals -/

section Transfer

variable {B B' : Set ℝ²}

theorem supportFn_eq_of_mem (hB : IsCompact B) (hB' : IsCompact B') (hsub : B' ⊆ B) {ψ : ℝ}
    {p : ℝ²} (hp : p ∈ B') (hpB : ⟪p, u ψ⟫ = supportFn B ψ) :
    supportFn B' ψ = supportFn B ψ :=
  le_antisymm (supportFn_mono hB ⟨p, hp⟩ hsub ψ) (hpB ▸ le_supportFn hB' hp ψ)

theorem edge_subset_of_sub (hsub : B' ⊆ B) {ψ : ℝ} (hh : supportFn B' ψ = supportFn B ψ) :
    edge B' ψ ⊆ edge B ψ := fun p hp => by
  rw [mem_edge_iff] at hp ⊢
  exact ⟨hsub hp.1, hp.2.trans hh⟩

theorem vtxP_eq_of_sub (hB : IsCompact B) (hB' : IsCompact B') (hne' : B'.Nonempty)
    (hsub : B' ⊆ B) {ψ : ℝ} (hh : supportFn B' ψ = supportFn B ψ) (hv : vtxP B ψ ∈ B') :
    vtxP B' ψ = vtxP B ψ := by
  have hne : B.Nonempty := hne'.mono hsub
  have he : edgeMax B' ψ = edgeMax B ψ := by
    apply le_antisymm
    · rw [← inner_vtxP_v B']
      exact inner_v_le_edgeMax hB (edge_subset_of_sub hsub hh (vtxP_mem_edge hB' hne' ψ))
    · rw [← inner_vtxP_v B]
      refine inner_v_le_edgeMax hB' ?_
      rw [mem_edge_iff, hh]
      exact ⟨hv, ((mem_edge_iff).1 (vtxP_mem_edge hB hne ψ)).2⟩
  rw [vtxP, vtxP, hh, he]

theorem vtxM_eq_of_sub (hB : IsCompact B) (hB' : IsCompact B') (hne' : B'.Nonempty)
    (hsub : B' ⊆ B) {ψ : ℝ} (hh : supportFn B' ψ = supportFn B ψ) (hv : vtxM B ψ ∈ B') :
    vtxM B' ψ = vtxM B ψ := by
  have hne : B.Nonempty := hne'.mono hsub
  have he : edgeMin B' ψ = edgeMin B ψ := by
    apply le_antisymm
    · rw [← inner_vtxM_v B]
      refine edgeMin_le_inner_v hB' ?_
      rw [mem_edge_iff, hh]
      exact ⟨hv, ((mem_edge_iff).1 (vtxM_mem_edge hB hne ψ)).2⟩
    · rw [← inner_vtxM_v B']
      exact edgeMin_le_inner_v hB (edge_subset_of_sub hsub hh (vtxM_mem_edge hB' hne' ψ))
  rw [vtxM, vtxM, hh, he]

/-- Two locally finite measures on `ℝ` that agree on the intervals `(x, y]` inside `(c, d)` agree
on `(c, d)`. -/
theorem restrict_Ioo_eq_of_Ioc {μ ν : Measure ℝ} [IsLocallyFiniteMeasure μ] {c d : ℝ}
    (h : ∀ x y, c < x → x < y → y < d → μ (Ioc x y) = ν (Ioc x y)) :
    μ.restrict (Ioo c d) = ν.restrict (Ioo c d) := by
  have hU : Ioo c d = ⋃ n : ℕ, Ioc (c + 1 / ((n : ℝ) + 1)) (d - 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [mem_Ioo, mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
      exact ⟨n, by linarith [min_le_left (x - c) (d - x)],
        by linarith [min_le_right (x - c) (d - x)]⟩
    · rintro ⟨n, h1, h2⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      constructor <;> linarith
  rw [hU, Measure.restrict_iUnion_congr]
  intro n
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  set a := c + 1 / ((n : ℝ) + 1)
  set b := d - 1 / ((n : ℝ) + 1)
  have ha : c < a := by linarith
  have hb : b < d := by linarith
  refine Measure.ext_of_Ioc' _ _ (fun x y _ => ?_) (fun x y _ => ?_)
  · rw [Measure.restrict_apply measurableSet_Ioc]
    exact (measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top |>.ne
  · rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      Ioc_inter_Ioc]
    rcases lt_or_ge (max x a) (min y b) with hlt | hge
    · exact h _ _ (ha.trans_le (le_max_right _ _)) hlt ((min_le_right _ _).trans_lt hb)
    · rw [Ioc_eq_empty (not_lt.2 hge), measure_empty, measure_empty]

/-- The arc functional `J(u_B^{a, b})` only sees the support function and the vertices `v⁺_B` on
the open range `(a, b)` of normals. -/
theorem arcJ_eq_of_sub (hB : IsCompact B) (hB' : IsCompact B') (hne' : B'.Nonempty)
    (hsub : B' ⊆ B) {a b : ℝ} (hh : ∀ ψ ∈ Ioo a b, supportFn B' ψ = supportFn B ψ)
    (hv : ∀ ψ ∈ Ioo a b, vtxP B ψ ∈ B') :
    arcJ B' a b = arcJ B a b := by
  have hne : B.Nonempty := hne'.mono hsub
  have hres : (sigmaK B').restrict (Ioo a b) = (sigmaK B).restrict (Ioo a b) := by
    refine restrict_Ioo_eq_of_Ioc fun x y hx hxy hy => ?_
    rw [sigmaK_Ioc hB' hne', sigmaK_Ioc hB hne, arcFn_sub hB' hne', arcFn_sub hB hne,
      vtxP_eq_of_sub hB hB' hne' hsub (hh x ⟨hx, hxy.trans hy⟩) (hv x ⟨hx, hxy.trans hy⟩),
      vtxP_eq_of_sub hB hB' hne' hsub (hh y ⟨hx.trans hxy, hy⟩) (hv y ⟨hx.trans hxy, hy⟩)]
    congr 2
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hxy.le] at hz
    exact hh z ⟨hx.trans_le hz.1, hz.2.trans_lt hy⟩
  unfold arcJ
  congr 1
  calc ∫ ψ in Ioo a b, supportFn B' ψ ∂(sigmaK B')
      = ∫ ψ in Ioo a b, supportFn B ψ ∂(sigmaK B') :=
        setIntegral_congr_fun measurableSet_Ioo fun ψ hψ => hh ψ hψ
    _ = ∫ ψ in Ioo a b, supportFn B ψ ∂(sigmaK B) := by rw [hres]

end Transfer

/-! ## The reflection in a vertical line -/

/-- The reflection `σ_c(p) = (2c − p₁, p₂)` in the vertical line `x = c`, as an affine map. -/
def reflV (c : ℝ) : ℝ² →ᵃ[ℝ] ℝ² :=
  ({ toFun := fun p => !₂[-p 0, p 1]
     map_add' := fun p q => by ext i; fin_cases i <;> simp; ring
     map_smul' := fun a p => by ext i; fin_cases i <;> simp } : ℝ² →ₗ[ℝ] ℝ²).toAffineMap +
    AffineMap.const ℝ ℝ² (!₂[2 * c, 0] : ℝ²)

theorem reflV_apply (c : ℝ) (p : ℝ²) : reflV c p = !₂[2 * c - p 0, p 1] := by
  simp only [reflV, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
    LinearMap.coe_mk, AddHom.coe_mk, AffineMap.const_apply]
  ext i; fin_cases i <;> simp; ring

/-! ## The bodies `B*`, `D*` of the paper -/

/-- `B* = conv(E_B([θ − ψ_G, θ]) ∪ {V_R})` for the cap `K*` of `G_θ` (before Lemma 19.3.3). -/
def BstarConv (θ : ℝ) : Set ℝ² :=
  convexHull ℝ (insert (VR (Kstar θ)) (tailPtB θ (Kstar θ) '' Icc (θ - psiG θ) θ))

/-- `D* = conv(E_D([0, ψ_G]) ∪ {V_L})`, the mirror image of `B*` (before Lemma 19.3.3). -/
def DstarConv (θ : ℝ) : Set ℝ² :=
  convexHull ℝ (insert (VL (Kstar θ)) (tailPtD (Kstar θ) '' Icc 0 (psiG θ)))

theorem al_pi_of_mem {θ φ ψ' : ℝ} (h : ψ' ∈ Ioo (al θ φ + π) (3 * π / 2)) :
    ∃ t ∈ Ioo φ θ, ψ' = al θ t + π :=
  ⟨ψ' - π - (π / 2 - θ), ⟨by simp only [al] at h; linarith [h.1], by linarith [h.2]⟩,
    by simp only [al]; ring⟩

theorem be_pi_of_mem {θ φ ψ' : ℝ} (h : ψ' ∈ Ioo (3 * π / 2) (be (θ - φ) + π)) :
    ∃ t ∈ Ioo 0 (θ - φ), ψ' = be t + π :=
  ⟨ψ' - π - π / 2, ⟨by linarith [h.1], by simp only [be] at h; linarith [h.2]⟩,
    by simp only [be]; ring⟩

namespace TailD

variable {θ φ ψ : ℝ} {f ρ : ℝ → ℝ} {E : Set ℝ} (H : TailD θ φ ψ f ρ E)
include H

set_option linter.unusedSectionVars false

local notation "𝒦" => capOf θ (sofaOfArm θ f)

local notation "𝔇" => Dcut θ φ (capOf θ (sofaOfArm θ f))

local notation "𝔅" => Bcut θ φ (capOf θ (sofaOfArm θ f))

/-- `conv(E_B([θ − ψ, θ]) ∪ {V_R})` for the cap `K`. -/
local notation "𝔅'" => convexHull ℝ (insert (VR 𝒦) (tailPtB θ 𝒦 '' Icc (θ - ψ) θ))

/-- `conv(E_D([0, ψ]) ∪ {V_L})` for the cap `K`. -/
local notation "𝔇'" => convexHull ℝ (insert (VL 𝒦) (tailPtD 𝒦 '' Icc 0 ψ))

theorem hT : θ - ψ ∈ Icc 0 θ := ⟨by linarith [H.hψχ, H.hφ0], by linarith [H.hψ0]⟩

theorem image_B : tailPtB θ 𝒦 '' Icc (θ - ψ) θ =
    (fun t => (!₂[EB1 θ f t, EB2 θ f t] : ℝ²)) '' Icc (θ - ψ) θ :=
  image_congr fun _ ht => Ch19P1932.TailD.tailPtB_eq H ⟨(hT H).1.trans ht.1, ht.2⟩

theorem image_D : tailPtD 𝒦 '' Icc 0 ψ =
    (fun t => (!₂[ED1 θ f t, ED2 θ f t] : ℝ²)) '' Icc 0 ψ :=
  image_congr fun _ ht => Ch19P1932.TailD.tailPtD_eq H ⟨ht.1, ht.2.trans (by linarith [H.hψχ, H.hφ0])⟩

theorem isCompact_B' : IsCompact 𝔅' := by
  refine AngledSofa.Teardrop.isCompact_convexHull (IsCompact.insert ?_ _)
  rw [image_B H]
  exact isCompact_Icc.image (by
    have := FiveSofa.continuous_EB1 (θ := θ) H.hf
    have := FiveSofa.continuous_EB2 (θ := θ) H.hf
    fun_prop)

theorem isCompact_D' : IsCompact 𝔇' := by
  refine AngledSofa.Teardrop.isCompact_convexHull (IsCompact.insert ?_ _)
  rw [image_D H]
  exact isCompact_Icc.image (by
    have := FiveSofa.continuous_ED1 (θ := θ) H.hf
    have := FiveSofa.continuous_ED2 (θ := θ) H.hf
    fun_prop)

theorem nonempty_B' : (𝔅').Nonempty := ⟨_, subset_convexHull ℝ _ (mem_insert _ _)⟩

theorem nonempty_D' : (𝔇').Nonempty := ⟨_, subset_convexHull ℝ _ (mem_insert _ _)⟩

theorem EB_mem_B' {t : ℝ} (ht : t ∈ Icc (θ - ψ) θ) : (!₂[EB1 θ f t, EB2 θ f t] : ℝ²) ∈ 𝔅' :=
  subset_convexHull ℝ _ (mem_insert_of_mem _ (by rw [image_B H]; exact ⟨t, ht, rfl⟩))

theorem ED_mem_D' {t : ℝ} (ht : t ∈ Icc 0 ψ) : (!₂[ED1 θ f t, ED2 θ f t] : ℝ²) ∈ 𝔇' :=
  subset_convexHull ℝ _ (mem_insert_of_mem _ (by rw [image_D H]; exact ⟨t, ht, rfl⟩))

theorem VR_mem_Bcut : VR 𝒦 ∈ 𝔅 := by
  have hV := C2076.P2052.VR_mem H.A.isCap H.A.grounded
  have hEB : (!₂[EB1 θ f θ, 0] : ℝ²) ∈ 𝒦 := by
    rw [H.A.mem_K_iff, mk_zero, mk_one, ← Ch19P1932.TailD.EB2_self H]
    exact H.memB ⟨by linarith [H.hψ0], le_rfl⟩
  have hℓ : EB1 θ f θ ≤ floorR 𝒦 := C2076.P2052.le_sliceR H.A.isCompact_K hEB
  rw [H.mem_Bcut]
  refine ⟨(H.A.mem_K_iff _).1 hV, fun r hr => ?_⟩
  have hc := H.clearB hr (x := θ) ⟨by linarith [H.hψ0], le_rfl⟩
  have hs : 0 ≤ sin (θ - r) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.2])
    (by linarith [hr.1, H.hφ0, H.hπ])
  rw [Ch19P1932.TailD.EB2_self H] at hc
  simp only [VR, mk_zero, mk_one]
  unfold aval at hc ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hℓ) hs]

theorem VL_mem_Dcut : VL 𝒦 ∈ 𝔇 := by
  have hV := C2076.P2052.VL_mem H.A.isCap H.A.grounded
  have hED : (!₂[ED1 θ f 0, 0] : ℝ²) ∈ 𝒦 := by
    rw [H.A.mem_K_iff, mk_zero, mk_one]
    have h := H.mem 0 ⟨le_rfl, H.hψ0.le⟩
    rwa [Ch19P1932.TailD.ED2_zero H] at h
  have hℓ : floorL 𝒦 ≤ ED1 θ f 0 := C2076.P2052.sliceL_le H.A.isCompact_K hED
  rw [H.mem_Dcut]
  refine ⟨(H.A.mem_K_iff _).1 hV, fun r hr => ?_⟩
  have hc := H.clear r hr 0 ⟨le_rfl, H.hψ0.le⟩
  have hs : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hr.1
    (by linarith [hr.2, H.hφ0, H.hπ])
  rw [Ch19P1932.TailD.ED2_zero H] at hc
  simp only [VL, mk_zero, mk_one]
  unfold bval at hc ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hℓ) hs]

theorem B'_sub : 𝔅' ⊆ 𝔅 := by
  refine convexHull_min (insert_subset (VR_mem_Bcut H) ?_) H.convex_Bcut
  rw [image_B H]
  rintro _ ⟨t, ht, rfl⟩
  exact H.EB_mem_Bcut ht

theorem D'_sub : 𝔇' ⊆ 𝔇 := by
  refine convexHull_min (insert_subset (VL_mem_Dcut H) ?_) H.convex_Dcut
  rw [image_D H]
  rintro _ ⟨t, ht, rfl⟩
  exact H.ED_mem_Dcut ht

theorem supportFn_B' {t : ℝ} (ht : t ∈ Icc φ θ) :
    supportFn 𝔅' (al θ t + π) = supportFn 𝔅 (al θ t + π) := by
  have hm : max t (θ - ψ) ∈ Icc (θ - ψ) θ := ⟨le_max_right _ _, max_le ht.2 (by linarith [H.hψ0])⟩
  refine supportFn_eq_of_mem H.isCompact_Bcut (isCompact_B' H) (B'_sub H) (EB_mem_B' H hm) ?_
  rw [H.supportFn_Bcut ht, FiveSofa.inner_u_al_pi, mk_zero, mk_one]

theorem supportFn_D' {t : ℝ} (ht : t ∈ Icc 0 (θ - φ)) :
    supportFn 𝔇' (be t + π) = supportFn 𝔇 (be t + π) := by
  have hm : min t ψ ∈ Icc 0 ψ := ⟨le_min ht.1 H.hψ0.le, min_le_right _ _⟩
  refine supportFn_eq_of_mem H.isCompact_Dcut (isCompact_D' H) (D'_sub H) (ED_mem_D' H hm) ?_
  rw [H.supportFn_Dcut ht, FiveSofa.inner_u_be_pi, mk_zero, mk_one]

theorem vtxP_B'_phi : vtxP 𝔅' (al θ φ + π) = vtxP 𝔅 (al θ φ + π) := by
  refine vtxP_eq_of_sub H.isCompact_Bcut (isCompact_B' H) (nonempty_B' H) (B'_sub H)
    (supportFn_B' H ⟨le_rfl, H.hφθ.le⟩) ?_
  rw [H.vtxP_Bcut_phi, H.joinB1, H.joinB2]
  exact EB_mem_B' H ⟨le_rfl, by linarith [H.hψ0]⟩

theorem vtxM_D'_chi : vtxM 𝔇' (be (θ - φ) + π) = vtxM 𝔇 (be (θ - φ) + π) := by
  refine vtxM_eq_of_sub H.isCompact_Dcut (isCompact_D' H) (nonempty_D' H) (D'_sub H)
    (supportFn_D' H ⟨by linarith [H.hφθ], le_rfl⟩) ?_
  rw [H.vtxM_Dcut_chi, ← H.join1, ← H.join2]
  exact ED_mem_D' H ⟨H.hψ0.le, le_rfl⟩

theorem arcJ_B' : arcJ 𝔅' (al θ φ + π) (3 * π / 2) = arcJ 𝔅 (al θ φ + π) (3 * π / 2) := by
  refine arcJ_eq_of_sub H.isCompact_Bcut (isCompact_B' H) (nonempty_B' H) (B'_sub H)
    (fun ψ' hψ' => ?_) (fun ψ' hψ' => ?_) <;> obtain ⟨t, ht, rfl⟩ := al_pi_of_mem hψ'
  · exact supportFn_B' H (Ioo_subset_Icc_self ht)
  · rw [H.vtxP_Bcut ht]
    exact EB_mem_B' H ⟨le_max_right _ _, max_le ht.2.le (by linarith [H.hψ0])⟩

theorem arcJ_D' :
    arcJ 𝔇' (3 * π / 2) (be (θ - φ) + π) = arcJ 𝔇 (3 * π / 2) (be (θ - φ) + π) := by
  refine arcJ_eq_of_sub H.isCompact_Dcut (isCompact_D' H) (nonempty_D' H) (D'_sub H)
    (fun ψ' hψ' => ?_) (fun ψ' hψ' => ?_) <;> obtain ⟨t, ht, rfl⟩ := be_pi_of_mem hψ'
  · exact supportFn_D' H (Ioo_subset_Icc_self ht)
  · rw [H.vtxP_Dcut ht]
    exact ED_mem_D' H ⟨le_min ht.1.le H.hψ0.le, min_le_right _ _⟩

/-- The triple `(K, B*, D*)` lies in `L_θ(φ, θ − φ)`. -/
theorem inTriples' : InTriplesI θ φ (θ - φ) 𝒦 𝔅' 𝔇' where
  cap := H.A.isCap
  grounded := H.A.grounded
  body_B := ⟨convex_convexHull ℝ _, isCompact_B' H, nonempty_B' H⟩
  body_D := ⟨convex_convexHull ℝ _, isCompact_D' H, nonempty_D' H⟩
  B_sub := (B'_sub H).trans inter_subset_left
  D_sub := (D'_sub H).trans inter_subset_left
  wallB t ht := by rw [supportFn_B' H ht]; exact H.wallB ht
  wallB_left := by rw [supportFn_B' H ⟨le_rfl, H.hφθ.le⟩]; exact H.wallB_left
  wallB_right := by rw [supportFn_B' H ⟨H.hφθ.le, le_rfl⟩]; exact H.wallB_right
  wallD t ht := by rw [supportFn_D' H ht]; exact H.wallD ht
  wallD_left := by rw [supportFn_D' H ⟨le_rfl, by linarith [H.hφθ]⟩]; exact H.wallD_left
  wallD_right := by
    rw [supportFn_D' H ⟨by linarith [H.hφθ], le_rfl⟩]; exact H.wallD_right

theorem mem_reflV_iff (p : ℝ²) : reflV (Mid θ f / 2) p ∈ 𝒦 ↔ p ∈ 𝒦 := by
  have e : ∀ q : ℝ², 2 * (Mid θ f / 2) - q 0 = Mid θ f - q 0 := fun q => by ring
  rw [reflV_apply, H.A.mem_K_iff, H.A.mem_K_iff, mk_zero, mk_one, e]
  constructor
  · intro h
    have := inCap_reflect H.hf h
    rwa [sub_sub_cancel] at this
  · exact inCap_reflect H.hf

theorem floorL_eq : floorL 𝒦 = Mid θ f - floorR 𝒦 := by
  have hR := (H.A.mem_K_iff _).1 (C2076.P2052.VR_mem H.A.isCap H.A.grounded)
  have hL := (H.A.mem_K_iff _).1 (C2076.P2052.VL_mem H.A.isCap H.A.grounded)
  simp only [VR, VL, mk_zero, mk_one] at hR hL
  have hR' : (!₂[Mid θ f - floorR 𝒦, 0] : ℝ²) ∈ 𝒦 := by
    rw [H.A.mem_K_iff, mk_zero, mk_one]; exact inCap_reflect H.hf hR
  have hL' : (!₂[Mid θ f - floorL 𝒦, 0] : ℝ²) ∈ 𝒦 := by
    rw [H.A.mem_K_iff, mk_zero, mk_one]; exact inCap_reflect H.hf hL
  have h1 := C2076.P2052.sliceL_le H.A.isCompact_K hR'
  have h2 := C2076.P2052.le_sliceR H.A.isCompact_K hL'
  simp only [floorL, floorR] at h1 h2 ⊢
  linarith

/-- `D*` is the mirror image of `B*` in the axis of the cap. -/
theorem D'_eq_reflect : 𝔇' = reflV (Mid θ f / 2) '' 𝔅' := by
  rw [AffineMap.image_convexHull, image_insert_eq, image_image]
  congr 1
  have hV : reflV (Mid θ f / 2) (VR 𝒦) = VL 𝒦 := by
    rw [reflV_apply, VR, VL, floorL_eq H]
    ext i; fin_cases i <;> simp; ring
  rw [hV, image_D H]
  congr 1
  ext p
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨θ - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    rw [Ch19P1932.TailD.tailPtB_eq H ⟨by linarith [hx.2, H.hψχ, H.hφ0], by linarith [hx.1]⟩,
      reflV_apply, mk_zero, mk_one, H.EB1_eq, H.EB2_eq, sub_sub_cancel]
    ext i; fin_cases i <;> simp; ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨θ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [Ch19P1932.TailD.tailPtB_eq H ⟨(hT H).1.trans ht.1, ht.2⟩, reflV_apply, mk_zero,
      mk_one, H.EB1_eq, H.EB2_eq]
    ext i; fin_cases i <;> simp; ring

/-- `Q_θ(K, B*, D*) = Q_θ(K, B_K, D_K)`. -/
theorem QθI_eq : QθI θ φ (θ - φ) 𝒦 𝔅' 𝔇' = QθI θ φ (θ - φ) 𝒦 𝔅 𝔇 := by
  unfold QθI
  rw [vtxP_B'_phi H, vtxM_D'_chi H, arcJ_B' H, arcJ_D' H]

end TailD

/-- `D*` is the mirror image of `B*`: the cap `K*` is symmetric under the reflection `σ_c` in a
vertical line `x = c`, and `D* = σ_c(B*)`. -/
theorem dstarConv_eq_reflect {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    ∃ c : ℝ, (∀ p : ℝ², reflV c p ∈ Kstar θ ↔ p ∈ Kstar θ) ∧
      DstarConv θ = reflV c '' BstarConv θ := by
  obtain ⟨f, ρ, E, G⟩ := tailG_exists h0 hc
  have H := G.tail
  unfold BstarConv DstarConv
  rw [G.kstar]
  exact ⟨Mid θ f / 2, TailD.mem_reflV_iff H, TailD.D'_eq_reflect H⟩

/-! ## Lemma 19.3.3 -/

/-- **Lemma 19.3.3** (the tail body of `G_θ`). Let `π/2 < θ ≤ θ_c`, with the cuts `φ = φ_G`,
`χ = θ − φ_G`, and put `T = θ − ψ_G`, `B* = conv(E_B([T, θ]) ∪ {V_R})` and `D*` its mirror image
`conv(E_D([0, ψ_G]) ∪ {V_L})` (`BstarConv`, `DstarConv`).

* (a) Both arms are nonnegative on `I_G = [φ, χ]` and positive in its interior, and `ρ_α ≤ 1`
  a.e. on `[T, θ]`.
* (b) `A_{E_B(t)}(r) ≥ 0` for `t ∈ [T, θ]`, `r ∈ [φ, θ]`, and `A_{E_B(t)}(φ) > 0` for
  `t ∈ (T, θ]`.
* (c) `(K*, B*, D*) ∈ L_θ`, `Y_{B*} = q(φ)`, `Y_{D*} = q(χ)` and `Q_θ(K*, B*, D*) = G(θ)`. -/
theorem lemma_19_3_3 {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    ((∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armF θ (Kstar θ) t) ∧
      (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armG θ (Kstar θ) t) ∧
      (∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armF θ (Kstar θ) t) ∧
      (∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armG θ (Kstar θ) t) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (θ - psiG θ) θ)), rhoAl θ (Kstar θ) t ≤ 1)) ∧
    ((∀ t ∈ Icc (θ - psiG θ) θ, ∀ r ∈ Icc (phiG θ) θ,
        0 ≤ wallAz θ (Kstar θ) (tailPtB θ (Kstar θ) t) r) ∧
      ∀ t ∈ Ioc (θ - psiG θ) θ, 0 < wallAz θ (Kstar θ) (tailPtB θ (Kstar θ) t) (phiG θ)) ∧
    (InTriplesI θ (phiG θ) (θ - phiG θ) (Kstar θ) (BstarConv θ) (DstarConv θ) ∧
      vtxP (BstarConv θ) (al θ (phiG θ) + π) = innerC θ (Kstar θ) (phiG θ) ∧
      vtxM (DstarConv θ) (be (θ - phiG θ) + π) = innerC θ (Kstar θ) (θ - phiG θ) ∧
      QθI θ (phiG θ) (θ - phiG θ) (Kstar θ) (BstarConv θ) (DstarConv θ) = Gval θ) := by
  obtain ⟨-, a1, a2, a3, a4, a5⟩ := lem1933a_holds Ch21.po Ch21.valid Ch21.sigma h0 hc
  refine ⟨⟨a1, a2, a3, a4, a5⟩, (lemma_19_3_3_b h0 hc).1, ?_⟩
  have hV : QθI θ (phiG θ) (θ - phiG θ) (Kstar θ) (Bstar θ) (Dstar θ) = Gval θ :=
    refValue_holds Ch21.po Ch21.valid Ch21.sigma θ h0 hc
  obtain ⟨f, ρ, E, G⟩ := tailG_exists h0 hc
  have H := G.tail
  have hφθ := H.hφθ
  have hφ0 := H.hφ0
  simp only [Bstar, Dstar] at hV
  unfold BstarConv DstarConv
  rw [G.kstar] at hV ⊢
  refine ⟨TailD.inTriples' H, ?_, ?_, ?_⟩
  · rw [TailD.vtxP_B'_phi H, H.vtxP_Bcut_phi, H.A.innerC_K ⟨hφ0, hφθ.le⟩]
  · rw [TailD.vtxM_D'_chi H, H.vtxM_Dcut_chi, H.A.innerC_K ⟨by linarith, by linarith⟩]
  · rw [TailD.QθI_eq H, hV]

end AngledSofa.Obtuse.PatternI.Ch19L1933
