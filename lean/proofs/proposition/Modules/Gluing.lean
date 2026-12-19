import Contraction

-- Place all observables in the middle state's Hilbert-Schmidt space.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a j l : Type} [Fintype a] [Fintype j] [Fintype l]
variable {C : j → M a} {D : l → M a} {ρ ω τ : M a}

def sqM (X : M a) := (Xᴴ * X).trace.re
def pairM (X Y : M a) := (Xᴴ * Y).trace.re
def place (r : Root ρ) (A : M a) := r.W * A * r.W
def pull (C : j → M a) (r : Root ω) (A : M a) := r.U * pushM (dag C) A * r.U

theorem mass_vec (X : M a) : mass (vec X) = sqM X := by
  simp only [sqM,mass,vec,dotProduct,Pi.star_apply,Fintype.sum_prod_type,trace,
    diag_apply,Matrix.mul_apply,conjTranspose_apply]
  rw [sum_comm]

theorem scaled_bound [DecidableEq a] (r : Root (gram C)) (t : Root (gram (dag C)))
    (X : M a) : mass ((matK (scaled r.U t.U C))ᴴ *ᵥ vec X) ≤ mass (vec X) := by
  let K := matK (scaled r.U t.U C)
  have hp := posSemidef_self_mul_conjTranspose K
  let h := hp.isHermitian
  let U := h.eigenvectorUnitary.val
  let f := h.eigenvalues
  have hu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  have hd : K*Kᴴ = U * diagonal (fun i => (f i : ℂ)) * Uᴴ := h.spectral_theorem
  have he (i : a × a) : f i ≤ 1 := by
    rcases (hp.eigenvalues_nonneg i).eq_or_lt with hi | hi
    · change 0 = f i at hi
      rw [← hi]; norm_num
    obtain ⟨hv,hv'⟩ := col_spec h i
    have hx : asM (U.col i) ≠ 0 := fun h0 => hv (congrArg vec h0)
    change (matK (scaled r.U t.U C) * (matK (scaled r.U t.U C))ᴴ) *ᵥ
      vec (asM (U.col i)) = _ at hv'
    conv_lhs at hv' => rw [← mulVec_mulVec,matK_adj,vec_push,vec_push]
    exact geom_eigen r t _ hx _ hi (congrArg asM hv')
  exact (spectral_bound K U f hu hd (vec X) 1 (fun i => Or.inl (he i))).trans_eq (one_mul _)

theorem pull_bound [DecidableEq a] (r : Root ρ) (t : Root ω)
    (hc : gram C = ρ) (ht : gram (dag C) = ω) (A : M a) :
    sqM (pull C t A) ≤ sqM (place r A) := by
  subst ρ ω
  have h := scaled_bound r t (place r A)
  rw [matK_adj,scaled_dag r.u t.u,vec_push,scaled_push t.u r.u,mass_vec,mass_vec] at h
  have e : pushM (dag C) (r.U * place r A * r.U) = pushM (dag C) A := by
    unfold place
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r.uw,Matrix.mul_assoc _ r.W,r.wu]
    unfold pushM
    apply sum_congr rfl
    intro i _
    have hh := congrArg Matrix.conjTranspose (supported r i)
    rw [conjTranspose_mul,r.p] at hh
    rw [dag,conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,hh,
      Matrix.mul_assoc _ r.P,supported r]
  rw [e] at h
  exact h

theorem place_h (r : Root ρ) {A : M a} (ha : A.IsHermitian) : (place r A)ᴴ = place r A := by
  simp only [place,conjTranspose_mul,ha.eq,r.w,Matrix.mul_assoc]

theorem pull_h (C : j → M a) (t : Root ω) {A : M a} (ha : A.IsHermitian) :
    (pull C t A)ᴴ = pull C t A := by
  simp only [pull,conjTranspose_mul,push_star,ha.eq,t.u,Matrix.mul_assoc]

def corr (C : j → M a) (A : M a) := (A * pushM C A).trace.re

theorem corr_rev (C : j → M a) (A : M a) : corr (dag C) A = corr C A := by
  rw [corr,corr,adj_trace C,trace_mul_comm]

theorem corr_pair (t : Root ω) (ht : gram (dag C) = ω) {A : M a} (ha : A.IsHermitian) :
    pairM (place t A) (pull C t A) = corr C A := by
  subst ω
  have hp : pushM (dag C) A * t.P = pushM (dag C) A := by
    unfold pushM
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [dag,conjTranspose_conjTranspose,Matrix.mul_assoc _ _ t.P,supportedR t]
  have hl : t.P * pushM (dag C) A = pushM (dag C) A := by
    have h := congrArg Matrix.conjTranspose hp
    rwa [conjTranspose_mul,t.p,push_star,ha.eq] at h
  have he : t.U * place t A * t.U = t.P * A * t.P := by
    unfold place
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,t.uw,Matrix.mul_assoc _ t.W,t.wu]
  rw [pairM,place_h t ha,pull,← Matrix.mul_assoc _ _ t.U,trace_mul_comm _ t.U,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc _ t.P,hl,
    trace_mul_comm _ (pushM _ _),← Matrix.mul_assoc,hp,← adj_trace C,corr]

end
end AMC

-- Both families have the middle state as their right marginal before transposition.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a j l : Type} [Fintype a] [Fintype j] [Fintype l]
variable {C : j → M a} {D : l → M a} {ρ ω τ : M a}

def glue (C : j → M a) (D : l → M a) (t : Root ω) (i : l × j) :=
  D i.1 * t.L * (C i.2)ᴴ

theorem glue_push (C : j → M a) (D : l → M a) (t : Root ω) (A : M a) :
    pushM (glue C D t) A = pushM D (t.L * pushM (dag C) A * t.L) := by
  simp only [glue,pushM,Fintype.sum_prod_type,dag,conjTranspose_mul,t.hl,
    conjTranspose_conjTranspose,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]

theorem glue_gram [DecidableEq a] (t : Root ω)
    (hc : gram (dag C) = ω) (hd : gram (dag D) = ω) :
    gram (glue C D t) = gram D := by
  have he : t.L * gram (dag C) * t.L = t.P := by
    rw [show t.L * gram (dag C) = t.L * (t.S * t.S) from congrArg (t.L * ·) (hc.trans t.ss.symm),← Matrix.mul_assoc,t.ls,t.ps,t.sl]
  have hs (i) : D i * t.P = D i := by
    clear hc
    subst ω
    exact supportedR t i
  rw [← push_one,glue_push,push_one,he]
  simp only [pushM,gram,hs]

theorem glue_right [DecidableEq a] (t : Root ω)
    (hc : gram (dag C) = ω) (hd : gram (dag D) = ω) :
    gram (dag (glue C D t)) = gram C := by
  trans gram (glue D C t)
  · unfold gram
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
    simp only [dag,glue,conjTranspose_mul,conjTranspose_conjTranspose,t.hl,Matrix.mul_assoc]
  exact glue_gram t hd hc

theorem glue_corr (C : j → M a) (D : l → M a) (t : Root ω) {A : M a}
    (ha : A.IsHermitian) :
    pairM (pull D t A) (pull C t A) = corr (glue C D t) A := by
  rw [pairM,pull_h D t ha,corr,glue_push,adj_trace D,pull,pull,
    ← Matrix.mul_assoc _ _ t.U,trace_mul_comm _ t.U]
  conv_rhs => rw [← Matrix.mul_assoc,trace_mul_comm _ t.L]
  simp only [Root.L,Matrix.mul_assoc]

end
end AMC

-- The squared norm of a linear combination plus two nonnegative deficits is a positive quadratic form.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a j l : Type} [Fintype a] [Fintype j] [Fintype l]
variable {C : j → M a} {D : l → M a} {ρ ω τ : M a}

theorem sqM_nn (X : M a) : 0 ≤ sqM X :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

theorem pair_sym (X Y : M a) : pairM X Y = pairM Y X := by
  have h := trace_conjTranspose (Xᴴ * Y)
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h
  rw [pairM,pairM,h]
  rfl

theorem sqM_sub (X Y : M a) : sqM (X-Y) = sqM X + sqM Y - 2 * pairM X Y := by
  have h := pair_sym Y X
  unfold pairM at *
  rw [sqM,conjTranspose_sub,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub]
  simp only [Complex.sub_re,sqM]
  linarith

theorem sqM_scale (x : ℝ) (X : M a) : sqM ((x : ℂ) • X) = x^2 * sqM X := by
  simp [sqM,conjTranspose_smul,pow_two,mul_assoc]

theorem pair_scale (x y : ℝ) (X Y : M a) :
    pairM ((x : ℂ) • X) ((y : ℂ) • Y) = x*y * pairM X Y := by
  simp [pairM,conjTranspose_smul,mul_assoc,mul_left_comm]

theorem pair_delta (X Y Z : M a) :
    pairM (X-Z) (Y-Z) = pairM X Y - pairM Z X - pairM Z Y + sqM Z := by
  have h := pair_sym X Z
  unfold pairM at *
  rw [conjTranspose_sub,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub]
  simp only [Complex.sub_re,sqM]
  linarith

theorem quadratic_triangle {l r d : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ x^2*l + y^2*r - x*y*(d-l-r)) :
    Real.sqrt d ≤ Real.sqrt l + Real.sqrt r := by
  have hl : 0 ≤ l := by simpa using h 1 0
  have hr : 0 ≤ r := by simpa using h 0 1
  let z := d-l-r
  have he : z^2 ≤ 4*l*r := by
    by_cases hz : l = 0
    · have e := h (r+1) (d-l-r)
      change 0 ≤ (r+1)^2*l + z^2*r - (r+1)*z*z at e
      rw [hz] at e ⊢
      nlinarith
    have e := h z (2*l)
    change 0 ≤ z^2*l + (2*l)^2*r - z*(2*l)*z at e
    apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hl (Ne.symm hz))).mp
    nlinarith
  have hh : z ≤ 2*Real.sqrt l*Real.sqrt r := by
    have he' : (2*Real.sqrt l*Real.sqrt r)^2 = 4*l*r := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hl,Real.sq_sqrt hr]; ring
    nlinarith [show 0 ≤ 2*Real.sqrt l*Real.sqrt r by positivity]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by unfold z at hh; nlinarith [Real.sq_sqrt hl,Real.sq_sqrt hr]⟩

variable {k : ℕ}
def adjust (s : Root ρ) (t : Root ω) (C : j → M a) (A : M a) :=
  sqM (place s A) + sqM (place t A) - 2 * corr C A

theorem adjust_nonneg [DecidableEq a] (s : Root ρ) (t : Root ω)
    (hc : gram C = ρ) (ht : gram (dag C) = ω) {A : M a} (ha : A.IsHermitian) :
    0 ≤ adjust s t C A := by
  have h := sqM_nn (place t A - pull C t A)
  rw [sqM_sub,corr_pair t ht ha] at h
  unfold adjust
  linarith [pull_bound s t hc ht A]

theorem adjust_quad [DecidableEq a] (s : Root ρ) (t : Root ω) (u : Root τ)
    (hc : gram C = ρ) (ht : gram (dag C) = ω)
    (hd : gram D = τ) (hu : gram (dag D) = ω) {A : M a} (ha : A.IsHermitian) (x y : ℝ) :
    0 ≤ x^2 * adjust s t C A + y^2 * adjust u t D A -
      x*y*(adjust u s (glue C D t) A - adjust s t C A - adjust u t D A) := by
  let X := pull C t A
  let Y := pull D t A
  let Z := place t A
  have hp := sqM_nn ((x : ℂ) • (X-Z) - ((-y : ℝ) : ℂ) • (Y-Z))
  rw [sqM_sub,sqM_scale,sqM_scale,pair_scale,sqM_sub,sqM_sub,pair_delta,
    pair_sym X Z,pair_sym Y Z,pair_sym X Y] at hp
  unfold X Y Z at hp
  rw [corr_pair t ht ha,corr_pair t hu ha,glue_corr C D t ha] at hp
  unfold adjust
  linarith only [hp,mul_le_mul_of_nonneg_left (pull_bound s t hc ht A) (sq_nonneg x),
    mul_le_mul_of_nonneg_left (pull_bound u t hd hu A) (sq_nonneg y)]

theorem adjust_sum [DecidableEq a] (s : Root ρ) (t : Root ω) (u : Root τ)
    (hc : gram C = ρ) (ht : gram (dag C) = ω)
    (hd : gram D = τ) (hu : gram (dag D) = ω)
    (A : Fin k → M a) (ha : ∀ i, (A i).IsHermitian) :
    Real.sqrt (∑ i, adjust u s (glue C D t) (A i)) ≤
    Real.sqrt (∑ i, adjust s t C (A i)) + Real.sqrt (∑ i, adjust u t D (A i)) := by
  apply quadratic_triangle
  intro x y
  have h := sum_nonneg (s := univ) fun i _ => adjust_quad s t u hc ht hd hu (ha i) x y
  simpa only [sum_sub_distrib,sum_add_distrib,← mul_sum] using h

end
end AMC
