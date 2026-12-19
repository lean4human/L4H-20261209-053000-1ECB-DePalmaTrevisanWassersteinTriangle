import Target

-- Adapted from ElonSG's arithmetic maximal correlation proof under CC BY 4.0.
-- https://github.com/lean4human/L4H-20261211-200714-2B66-ArithmeticMaximalCorrelationTensorPowerLimit/tree/87a179c1cbe4a06a6d66911358569dff9a7233bb/lean/proofs/proposition
-- https://creativecommons.org/licenses/by/4.0/
-- The single-copy contraction is isolated here, with the unit-eigenspace analysis removed.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev M (a : Type) := Matrix a a ℂ
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
abbrev Rect (a b : Type) := Matrix a b ℂ

def pushM (H : j → Rect a b) (X : M b) := ∑ i, H i * X * (H i)ᴴ

omit [Fintype a] in
theorem push_star (H : j → Rect a b) (X : M b) :
    (pushM H X)ᴴ = pushM H Xᴴ := by
  simp [pushM,conjTranspose_sum,Matrix.mul_assoc]

def E (S : M a) (X : Rect a b) : ℝ := ((S * S) * (X * Xᴴ)).trace.re

theorem energy (S : M a) (X : Rect a b) (hs : Sᴴ = S) :
    E S X = ((S*X) * (S*X)ᴴ).trace.re := by
  unfold E
  rw [conjTranspose_mul,hs,← Matrix.mul_assoc _ Xᴴ S,trace_mul_comm _ S,← Matrix.mul_assoc S,← Matrix.mul_assoc S,Matrix.mul_assoc (S*S)]

theorem energy_nn {S : M a} (hs : Sᴴ = S) (X : Rect a b) : 0 ≤ E S X := by
  rw [energy S X hs]
  exact (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (S*X)).trace_nonneg).1

theorem energy_zero {S : M a} (hs : Sᴴ = S) {X : Rect a b} (h : E S X = 0) : S * X = 0 := by
  rw [energy S X hs] at h
  have he := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (S*X)).trace_nonneg).2
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp (Complex.ext h he.symm)

theorem energy_smul (S : M a) (X : Rect a b) (c : ℝ) :
    E S ((c : ℂ) • X) = c^2 * E S X := by
  simp [E,conjTranspose_smul,pow_two,mul_assoc]

structure Channel (S : M a) (T : M b) (H : j → Rect a b) (P : M a) : Prop where
  hs : Sᴴ = S
  unit : ∑ i, H i * (H i)ᴴ = P
  left : ∀ i, P * H i = H i
  right : Pᴴ = P
  preserve : ∀ X, ((S*S) * pushM H X).trace = ((T*T) * X).trace
  faithful : ∀ X, P * X = X → S * X = 0 → X = 0

variable {S P : M a} {T : M b} {H : j → Rect a b}

theorem Channel.support (h : Channel S T H P) (X : M b) : P * pushM H X = pushM H X := by
  simp [pushM,Finset.mul_sum,← Matrix.mul_assoc,h.left]

theorem Channel.supportR (h : Channel S T H P) (X : M b) : pushM H X * P = pushM H X := by
  have e := congrArg Matrix.conjTranspose (h.support Xᴴ)
  simpa only [conjTranspose_mul,push_star,conjTranspose_conjTranspose,h.right] using e

theorem Channel.variance (h : Channel S T H P) (X : M b) :
    ∑ i, (H i * X - pushM H X * H i) * (H i * X - pushM H X * H i)ᴴ =
      pushM H (X * Xᴴ) - pushM H X * (pushM H X)ᴴ := by
  let Y := pushM H X
  have e (i : j) :
      (H i * X - Y * H i) * (H i * X - Y * H i)ᴴ =
        H i * (X * Xᴴ) * (H i)ᴴ - H i * X * (H i)ᴴ * Yᴴ -
        (Y * (H i * Xᴴ * (H i)ᴴ) - Y * (H i * (H i)ᴴ) * Yᴴ) := by
    simp only [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  unfold Y at e
  simp_rw [e,sum_sub_distrib,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [h.unit]
  change pushM H (X * Xᴴ) - pushM H X * Yᴴ -
    (Y * pushM H Xᴴ - Y * P * Yᴴ) = _
  rw [← push_star,show Y * P = Y from h.supportR X,sub_self,sub_zero]

theorem Channel.energy_diff (h : Channel S T H P) (X : M b) :
    E T X - E S (pushM H X) = ∑ i, E S (H i * X - pushM H X * H i) := by
  unfold E
  rw [← h.preserve,← Complex.sub_re,← trace_sub,← mul_sub,← h.variance]
  simp [Finset.mul_sum,trace_sum,Complex.re_sum]

theorem Channel.bound (h : Channel S T H P) (X : M b) :
    E S (pushM H X) ≤ E T X := by
  rw [← sub_nonneg,h.energy_diff]
  exact sum_nonneg fun i _ => energy_nn h.hs _


end
end AMC
namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]

def leftM (ρ : M (a × b)) : M a := Matrix.of fun i k => ∑ l, ρ (i,l) (k,l)
def rightM (ρ : M (a × b)) : M b := Matrix.of fun i k => ∑ l, ρ (l,i) (l,k)
def moment (ρ : M (a × b)) (X : M a) (Y : M b) :=
  (Matrix.kroneckerMap (· * ·) X Yᴴ * ρ).trace
def bi (C : j → Rect a b) : M (a × b) := Matrix.of fun x y =>
  ∑ i, C i x.1 x.2 * star (C i y.1 y.2)
def gram (C : j → Rect a b) := ∑ i, C i * (C i)ᴴ
def dag (C : j → Rect a b) := fun i => (C i)ᴴ

theorem factorMatrix {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (u : A) (hu : 0 ≤ u) : ∃ v : A, u = v * star v :=
  CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hu

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem decomp [DecidableEq a] [DecidableEq b] (ρ : M (a × b)) (h : ρ.PosSemidef) :
    ∃ C : (a × b) → Rect a b, ρ = bi C := by
  obtain ⟨B,hb⟩ := factorMatrix ρ (Matrix.nonneg_iff_posSemidef.mpr h)
  refine ⟨fun i => Matrix.of fun x y => B (x,y) i,?_⟩
  rw [hb]
  ext x y : 1
  rfl

omit [Fintype a] in
theorem bi_left (C : j → Rect a b) : leftM (bi C) = gram C := by
  ext i k : 1
  simp only [leftM,bi,Matrix.of_apply,gram,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply]
  rw [sum_comm]

omit [Fintype b] in
theorem bi_right (C : j → Rect a b) : rightM (bi C) = (gram (dag C))ᵀ := by
  ext i k : 1
  simp only [rightM,bi,Matrix.of_apply,gram,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    dag,transpose_apply,star_star]
  rw [sum_comm]
  simp only [mul_comm]

theorem left_trace (ρ : M (a × b)) : (leftM ρ).trace = ρ.trace := by
  simp [trace,leftM,Fintype.sum_prod_type]

theorem bi_moment (C : j → Rect a b) (X : M a) (Y : M b) (hy : Y.IsHermitian) :
    moment (bi C) X Y = (X * pushM C Yᵀ).trace := by
  rw [moment,hy.eq]
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    bi,Matrix.of_apply,pushM,Matrix.sum_apply,conjTranspose_apply,transpose_apply,mul_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  ring

theorem adj_trace (C : j → Rect a b) (X : M a) (Y : M b) :
    (X * pushM C Y).trace = (pushM (dag C) X * Y).trace := by
  simp only [pushM,dag,conjTranspose_conjTranspose,Finset.mul_sum,Finset.sum_mul,trace_sum]
  apply sum_congr rfl
  intro i _
  rw [← Matrix.mul_assoc X,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

omit [Fintype a] in
theorem push_one [DecidableEq b] (C : j → Rect a b) : pushM C 1 = gram C := by
  simp [pushM,gram]

theorem tr_push (C : j → Rect a b) (Y : M b) :
    (pushM C Y).trace = (gram (dag C) * Y).trace := by
  classical
  simpa [push_one] using adj_trace C 1 Y


end
end AMC
namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]

structure Root (A : M a) where
  W : M a
  U : M a
  P : M a
  w : Wᴴ = W
  u : Uᴴ = U
  p : Pᴴ = P
  eq : W * W * (W * W) = A
  wu : W*U = P
  uw : U*W = P
  pw : P*W = W
  pu : P*U = U

theorem has_root [DecidableEq a] (A : M a) (ha : A.PosSemidef) : Nonempty (Root A) := by
  let h := ha.isHermitian
  let L := Unitary.conjStarAlgAut ℂ (M a) h.eigenvectorUnitary
  let w (i : a) := Real.sqrt (Real.sqrt (h.eigenvalues i))
  let u (i : a) := (w i)⁻¹
  let p (i : a) := w i * u i
  let R (f : a → ℝ) := L (diagonal (fun i => (f i : ℂ)))
  have hh (f : a → ℝ) : (R f)ᴴ = R f := by
    change star (L _) = _
    rw [← map_star]
    have hm : star (diagonal (fun i => (f i : ℂ))) = diagonal (fun i => (f i : ℂ)) := by
      ext i j : 1
      change (diagonal (fun i => (f i : ℂ)))ᴴ i j = _
      by_cases e : i = j <;> simp [e,Ne.symm]
    rw [hm]
  have mul (f g : a → ℝ) : R f * R g = R (fun i => f i * g i) := by
    simp [R,← map_mul,diagonal_mul_diagonal]
  refine ⟨⟨R w,R u,R p,hh _,hh _,hh _,?_,mul w u,?_,?_,?_⟩⟩
  · have he : R h.eigenvalues = A := h.spectral_theorem.symm
    rw [mul,mul,← he]
    apply congrArg R
    funext i
    have hn : 0 ≤ h.eigenvalues i := ha.eigenvalues_nonneg i
    simp [w,Real.mul_self_sqrt,hn]
  · rw [mul]
    exact congrArg R (funext fun i => mul_comm _ _)
  · rw [mul]
    apply congrArg R
    funext i
    simp [p,u]
  · rw [mul]
    apply congrArg R
    funext i
    by_cases e : w i = 0 <;> simp [p,u,e]

variable {A : M a}
def Root.S (r : Root A) := r.W * r.W
def Root.L (r : Root A) := r.U * r.U
theorem Root.hs (r : Root A) : r.Sᴴ = r.S := by rw [S,conjTranspose_mul,r.w]
theorem Root.hl (r : Root A) : r.Lᴴ = r.L := by rw [L,conjTranspose_mul,r.u]
theorem Root.ps (r : Root A) : r.P * r.S = r.S := by rw [S,← Matrix.mul_assoc,r.pw]
theorem Root.pl (r : Root A) : r.P * r.L = r.L := by rw [L,← Matrix.mul_assoc,r.pu]
theorem Root.wp (r : Root A) : r.W * r.P = r.W := by
  have h := congrArg Matrix.conjTranspose r.pw
  rwa [conjTranspose_mul,r.w,r.p] at h
theorem Root.up (r : Root A) : r.U * r.P = r.U := by
  have h := congrArg Matrix.conjTranspose r.pu
  rwa [conjTranspose_mul,r.u,r.p] at h
theorem Root.ls (r : Root A) : r.L * r.S = r.P := by
  rw [L,S,Matrix.mul_assoc,← Matrix.mul_assoc r.U r.W,r.uw,r.pw,r.uw]
theorem Root.sl (r : Root A) : r.S * r.L = r.P := by
  rw [S,L,Matrix.mul_assoc,← Matrix.mul_assoc r.W r.U,r.wu,r.pu,r.wu]
theorem Root.ss (r : Root A) : r.S * r.S = A := r.eq
theorem gram_psd (C : j → Rect a b) : (gram C).PosSemidef := by
  unfold gram
  apply Matrix.posSemidef_sum
  exact fun i _ => posSemidef_self_mul_conjTranspose _

end
end AMC

-- The support identities make both variance estimates faithful on the relevant matrices.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
variable {C : j → Rect a b}

omit [Fintype a] [Fintype b] [Fintype j] in
theorem dag_dag (C : j → Rect a b) : dag (dag C) = C := by
  funext i
  simp [dag]

theorem supported (r : Root (gram C)) (i : j) : r.P * C i = C i := by
  classical
  let D := r.P - 1
  have he : D * gram C = 0 := by
    rw [show D * gram C = D * (r.S * r.S) from congrArg (D * ·) r.ss.symm,
      ← Matrix.mul_assoc]
    unfold D
    rw [sub_mul,r.ps,one_mul,sub_self,zero_mul]
  have hz : (∑ k, ((D * C k) * (D * C k)ᴴ).trace) = 0 := by
    have hh := congrArg (fun X : M a => (X * Dᴴ).trace) he
    simpa [gram,trace_sum,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc] using hh
  have h0 := trace_mul_conjTranspose_self_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun k _ =>
      (posSemidef_self_mul_conjTranspose (D * C k)).trace_nonneg)).mp hz i (mem_univ _))
  rwa [show D = r.P - 1 from rfl,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at h0

theorem supportedR (t : Root (gram (dag C))) (i : j) : C i * t.P = C i := by
  have h := congrArg Matrix.conjTranspose (supported t i)
  simpa [dag,t.p] using h

def side (C : j → Rect a b) (r : Root (gram C)) := fun i => r.L * C i
theorem side_eq (r : Root (gram C)) (i : j) : r.S * side C r i = C i := by
  rw [side,← Matrix.mul_assoc,r.sl,supported r]

theorem side_channel (r : Root (gram C)) (T : M b) (ht : T*T = gram (dag C)) :
    Channel r.S T (side C r) r.P := by
  refine ⟨r.hs,?_,?_,r.p,?_,?_⟩
  · have h : gram (side C r) = r.L * gram C * r.L := by
      simp only [side,gram,conjTranspose_mul,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]
      apply sum_congr rfl
      intro i _
      exact congrArg (fun R => r.L * (C i * ((C i)ᴴ * R))) r.hl
    change gram (side C r) = _
    rw [h,show r.L * gram C = r.L * (r.S * r.S) from congrArg (r.L * ·) r.ss.symm,
      ← Matrix.mul_assoc,r.ls,r.ps,r.sl]
  · intro i
    rw [side,← Matrix.mul_assoc,r.pl]
  · intro X
    have e : r.S * pushM (side C r) X * r.S = pushM C X := by
      unfold pushM
      rw [Finset.mul_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      have he := congrArg Matrix.conjTranspose (side_eq r i)
      rw [conjTranspose_mul,r.hs] at he
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,side_eq,Matrix.mul_assoc _ _ r.S,he]
    rw [ht,← tr_push,← e,trace_mul_cycle r.S (pushM (side C r) X) r.S]
  intro X hx he
  rw [← hx,← r.ls,Matrix.mul_assoc,he,mul_zero]


end
end AMC
namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
variable {C : j → Rect a b}

def scaled (U : M a) (V : M b) (C : j → Rect a b) := fun i => U * C i * V

omit [Fintype j] in
theorem scaled_dag {U : M a} {V : M b} (hu : Uᴴ = U) (hv : Vᴴ = V) :
    dag (scaled U V C) = scaled V U (dag C) := by
  funext i
  simp only [dag,scaled,conjTranspose_mul,hu,hv,Matrix.mul_assoc]

theorem scaled_push {U : M a} {V : M b} (hu : Uᴴ = U) (hv : Vᴴ = V) (Y : M b) :
    pushM (scaled U V C) Y = U * pushM C (V * Y * V) * U := by
  simp only [pushM,scaled,conjTranspose_mul,hu,hv,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]

theorem intertwine (r : Root (gram C)) (V : M b) (hv : Vᴴ = V) (Y : M b) :
    r.U * pushM (scaled r.U V C) Y * r.U = pushM (side C r) (V * Y * V) := by
  rw [scaled_push r.u hv]
  have h : pushM (side C r) (V * Y * V) = r.L * pushM C (V * Y * V) * r.L := by
    simp only [side,pushM,Finset.mul_sum,Finset.sum_mul,conjTranspose_mul,r.hl,Matrix.mul_assoc]
  rw [h]
  simp only [Root.L,Matrix.mul_assoc]

theorem recovered (r : Root (gram C)) (V : M b) (hv : Vᴴ = V) (Y : M b) :
    r.W * (r.U * pushM (scaled r.U V C) Y * r.U) * r.W = pushM (scaled r.U V C) Y := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r.wu,Matrix.mul_assoc _ r.U,r.uw,
    scaled_push r.u hv,← Matrix.mul_assoc,← Matrix.mul_assoc,r.pu,Matrix.mul_assoc _ r.U,r.up]

theorem geom_eigen [DecidableEq a] [DecidableEq b]
    (r : Root (gram C)) (t : Root (gram (dag C)))
    (X : M a) (hx : X ≠ 0) (c : ℝ) (hc : 0 < c)
    (he : pushM (scaled r.U t.U C) (pushM (dag (scaled r.U t.U C)) X) = (c : ℂ) • X) :
    c ≤ 1 := by
  let Z := r.U * X * r.U
  have he' := congrArg (fun A : M a => r.U * A * r.U) he
  rw [intertwine r t.U t.u,scaled_dag r.u t.u,intertwine t r.U r.u,
    Matrix.mul_smul,Matrix.smul_mul] at he'
  have hr := recovered r t.U t.u (pushM (dag (scaled r.U t.U C)) X)
  rw [he] at hr
  simp only [Matrix.mul_smul,Matrix.smul_mul] at hr
  have hh : r.W * Z * r.W = X :=
    smul_right_injective _ (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0) hr
  have hz : Z ≠ 0 := by intro h; apply hx; rw [← hh,h,mul_zero,zero_mul]
  have hp : r.P * Z = Z := by
    unfold Z
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r.pu]
  have h1 := side_channel r t.S t.ss
  have h2 := side_channel t r.S (by rw [dag_dag,r.ss])
  have hepos : 0 < E r.S Z := lt_of_le_of_ne (energy_nn r.hs Z) fun h =>
    hz (h1.faithful Z hp (energy_zero r.hs h.symm))
  have heq := (h1.bound (pushM (side (dag C) t) Z)).trans (h2.bound Z)
  rw [show pushM (side C r) (pushM (side (dag C) t) Z) = (c : ℂ) • Z from he',
    energy_smul] at heq
  have h : c^2 ≤ 1 := (mul_le_mul_iff_left₀ hepos).mp (by simpa using heq)
  nlinarith

end
end AMC
namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]

def vec (X : M a) : a × a → ℂ := fun p => X p.1 p.2
def asM (x : a × a → ℂ) : M a := Matrix.of fun i k => x (i,k)
def matK (C : j → Rect a b) : Rect (a × a) (b × b) := Matrix.of fun x y =>
  ∑ i, C i x.1 y.1 * star (C i x.2 y.2)

omit [Fintype a] [Fintype b] in
theorem matK_adj (C : j → Rect a b) : (matK C)ᴴ = matK (dag C) := by
  ext i k : 1
  simp [matK,dag,star_sum,mul_comm]

omit [Fintype a] in
theorem vec_push (C : j → Rect a b) (Y : M b) :
    matK C *ᵥ vec Y = vec (pushM C Y) := by
  funext x
  simp only [matK,vec,mulVec,dotProduct,Matrix.of_apply, pushM,Matrix.sum_apply,
    Matrix.mul_apply,conjTranspose_apply,sum_mul,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

def mass (x : a → ℂ) := (star x ⬝ᵥ x).re

theorem mass_eq (x : a → ℂ) : mass x = ∑ i, ‖x i‖^2 := by
  have h : star x ⬝ᵥ x = ((∑ i, ‖x i‖^2 : ℝ) : ℂ) := by
    simp [dotProduct,Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rw [mass,h,Complex.ofReal_re]

theorem diagonal_bound [DecidableEq a] (y : a → ℂ) (ev : a → ℝ) (q : ℝ)
    (h : ∀ i, ev i ≤ q ∨ y i = 0) :
    (star y ⬝ᵥ (diagonal (fun i => (ev i : ℂ)) *ᵥ y)).re ≤ q * mass y := by
  rw [mass_eq,mul_sum,dotProduct,Complex.re_sum]
  apply sum_le_sum
  intro i _
  have he : star (y i) * ((ev i : ℂ) * y i) =
      ((ev i * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
      Complex.star_def,mul_left_comm]
  have hd : (diagonal (fun i => (ev i : ℂ)) *ᵥ y) i = (ev i : ℂ) * y i := by
    simp [mulVec,dotProduct,diagonal_apply]
  rw [Pi.star_apply,hd,he,Complex.ofReal_re]
  rcases h i with hi|hi
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  simp [hi]

theorem spectral_bound [DecidableEq a] (K : Rect a b) (U : M a) (f : a → ℝ)
    (hu : U * Uᴴ = 1) (hd : K * Kᴴ = U * diagonal (fun i => (f i : ℂ)) * Uᴴ)
    (y : a → ℂ) (q : ℝ) (hy : ∀ i, f i ≤ q ∨ (Uᴴ *ᵥ y) i = 0) :
    mass (Kᴴ *ᵥ y) ≤ q * mass y := by
  have h := diagonal_bound (Uᴴ *ᵥ y) f q hy
  have he : mass (Uᴴ *ᵥ y) = mass y := by
    rw [mass,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,
      mulVec_mulVec,hu,one_mulVec]
    rfl
  rw [he,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,
    mulVec_mulVec,mulVec_mulVec,← hd] at h
  rw [mass,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec]
  exact h

theorem col_spec [DecidableEq a] {A : M a} (h : A.IsHermitian) (i : a) :
    let U := h.eigenvectorUnitary.val
    U.col i ≠ 0 ∧ A *ᵥ U.col i = (h.eigenvalues i : ℂ) • U.col i := by
  let U := h.eigenvectorUnitary.val
  have hu : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  constructor
  · intro e
    have hz : (Uᴴ * U) i i = 0 := by
      change Uᴴ.row i ⬝ᵥ U.col i = 0
      rw [e,dotProduct_zero]
    simp [hu] at hz
  have he : U.col i = (h.eigenvectorBasis i).ofLp :=
    funext fun k => h.eigenvectorUnitary_apply k i
  change A *ᵥ U.col i = (h.eigenvalues i : ℂ) • U.col i
  rw [he,h.mulVec_eigenvectorBasis]
  ext k
  simp [Complex.real_smul]


end
end AMC
