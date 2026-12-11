module

public import EDP.Basico
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Equação de Laplace: separação de variáveis

Resolução: `notebooks/04_laplace/01_separacao_variaveis.ipynb`, Ex01 a Ex04.

* Retângulo: `Σ c_n sinh(a_n y) sin(a_n x)` é harmônica, nula em `x = 0`, `y = 0`
  e, com `a_n L = n π`, em `x = L`. Em `y = b` ela vale a série de senos com
  coeficientes `c_n sinh(a_n b)`, que o notebook iguala aos de `f`.
* Disco unitário: `α + Σ r^n (A_n cos nθ + B_n sin nθ)` é harmônica em polares
  e, em `r = 1`, vale a série de Fourier `α + Σ (A_n cos nθ + B_n sin nθ)`.

O Laplaciano polar aparece multiplicado por `r²`, como `r ∂r(r ∂r u) + ∂θθ u`,
para não dividir por `r`. As provas valem para quaisquer coeficientes e `N`.
-/

open Real

public section

namespace EDP.Laplace

/-! ## Retângulo -/

/-- `Σ_{n < N} c_n sinh(a_n y) sin(a_n x)`. -/
@[expose] noncomputable def retangulo (a c : ℕ → ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, c n * sinh (a n * y) * sin (a n * x)

theorem retangulo_laplace (a c : ℕ → ℝ) (N : ℕ) (x y : ℝ) :
    deriv (fun x => deriv (fun x => retangulo a c N x y) x) x
      + deriv (fun y => deriv (fun y => retangulo a c N x y) y) y = 0 := by
  unfold retangulo
  have ux : ∀ x, deriv (fun x => ∑ n ∈ Finset.range N, c n * sinh (a n * y) * sin (a n * x)) x
      = ∑ n ∈ Finset.range N, a n * (c n * sinh (a n * y)) * cos (a n * x) := fun x =>
    (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
      seno_x (a n) (c n * sinh (a n * y)) x).deriv
  have uy : ∀ y, deriv (fun y => ∑ n ∈ Finset.range N, c n * sinh (a n * y) * sin (a n * x)) y
      = ∑ n ∈ Finset.range N, a n * c n * cosh (a n * y) * sin (a n * x) := fun y =>
    (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
      (senoh_y (a n) (c n) y).mul_const (sin (a n * x))).deriv
  have uxx : HasDerivAt
      (fun x => ∑ n ∈ Finset.range N, a n * (c n * sinh (a n * y)) * cos (a n * x))
      (∑ n ∈ Finset.range N, -a n * (a n * (c n * sinh (a n * y))) * sin (a n * x)) x :=
    HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
      cosseno_x (a n) (a n * (c n * sinh (a n * y))) x
  have uyy : HasDerivAt
      (fun y => ∑ n ∈ Finset.range N, a n * c n * cosh (a n * y) * sin (a n * x))
      (∑ n ∈ Finset.range N, a n * (a n * c n) * sinh (a n * y) * sin (a n * x)) y :=
    HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
      (cossenoh_y (a n) (a n * c n) y).mul_const (sin (a n * x))
  simp_rw [ux, uy]
  rw [uxx.deriv, uyy.deriv, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun n _ => by ring

theorem retangulo_esquerda (a c : ℕ → ℝ) (N : ℕ) (y : ℝ) : retangulo a c N 0 y = 0 := by
  simp [retangulo]

theorem retangulo_direita (a c : ℕ → ℝ) (N : ℕ) {L : ℝ} (ha : ∀ n : ℕ, a n * L = n * π) (y : ℝ) :
    retangulo a c N L y = 0 := by
  simp [retangulo, ha]

theorem retangulo_base (a c : ℕ → ℝ) (N : ℕ) (x : ℝ) : retangulo a c N x 0 = 0 := by
  simp [retangulo]

/-- No lado de cima sobra uma série de senos com coeficientes `c_n sinh(a_n b)`. -/
theorem retangulo_topo (a c : ℕ → ℝ) (N : ℕ) (x b : ℝ) :
    retangulo a c N x b = ∑ n ∈ Finset.range N, (c n * sinh (a n * b)) * sin (a n * x) := by
  rw [retangulo]

/-! ## Disco unitário -/

/-- `r · d/dr rⁿ = n rⁿ`, sem dividir por `r`. -/
theorem euler_pow (n : ℕ) (r : ℝ) : r * (n * r ^ (n - 1)) = n * r ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- `d/dθ (A cos mθ + B sin mθ)`. -/
theorem angular (m A B θ : ℝ) : HasDerivAt (fun θ => A * cos (m * θ) + B * sin (m * θ))
    (-m * A * sin (m * θ) + m * B * cos (m * θ)) θ :=
  (cosseno_x m A θ).add (seno_x m B θ)

/-- `d/dθ (-m A sin mθ + m B cos mθ)`: a segunda derivada é `-m²` vezes a função. -/
theorem angular2 (m A B θ : ℝ) : HasDerivAt (fun θ => -m * A * sin (m * θ) + m * B * cos (m * θ))
    (m * (-m * A) * cos (m * θ) + -m * (m * B) * sin (m * θ)) θ :=
  (seno_x m (-m * A) θ).add (cosseno_x m (m * B) θ)

/-- `α + Σ_{n < N} rⁿ (A_n cos nθ + B_n sin nθ)`. -/
@[expose] noncomputable def disco (α : ℝ) (A B : ℕ → ℝ) (N : ℕ) (r θ : ℝ) : ℝ :=
  α + ∑ n ∈ Finset.range N, r ^ n * (A n * cos (n * θ) + B n * sin (n * θ))

/-- `r ∂r(r ∂r u) + ∂θθ u = 0`, isto é, `r² Δu = 0` em polares. -/
theorem disco_laplace (α : ℝ) (A B : ℕ → ℝ) (N : ℕ) (r θ : ℝ) :
    deriv (fun r => r * deriv (fun r => disco α A B N r θ) r) r * r
      + deriv (fun θ => deriv (fun θ => disco α A B N r θ) θ) θ = 0 := by
  unfold disco
  have ur : ∀ r, r * deriv (fun r => α + ∑ n ∈ Finset.range N,
        r ^ n * (A n * cos (n * θ) + B n * sin (n * θ))) r
      = ∑ n ∈ Finset.range N, n * r ^ n * (A n * cos (n * θ) + B n * sin (n * θ)) := by
    intro r
    have h : HasDerivAt
        (fun r => α + ∑ n ∈ Finset.range N, r ^ n * (A n * cos (n * θ) + B n * sin (n * θ)))
        (0 + ∑ n ∈ Finset.range N, n * r ^ (n - 1) * (A n * cos (n * θ) + B n * sin (n * θ))) r :=
      (hasDerivAt_const r α).add (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
        (hasDerivAt_pow n r).mul_const (A n * cos (n * θ) + B n * sin (n * θ)))
    rw [h.deriv, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    linear_combination (A n * cos (n * θ) + B n * sin (n * θ)) * euler_pow n r
  have urr : HasDerivAt
      (fun r => ∑ n ∈ Finset.range N, n * r ^ n * (A n * cos (n * θ) + B n * sin (n * θ)))
      (∑ n ∈ Finset.range N, n * (n * r ^ (n - 1)) * (A n * cos (n * θ) + B n * sin (n * θ))) r :=
    HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
      ((hasDerivAt_pow n r).const_mul (n : ℝ)).mul_const (A n * cos (n * θ) + B n * sin (n * θ))
  have uθ : ∀ θ, deriv (fun θ => α + ∑ n ∈ Finset.range N,
        r ^ n * (A n * cos (n * θ) + B n * sin (n * θ))) θ
      = 0 + ∑ n ∈ Finset.range N, r ^ n * (-n * A n * sin (n * θ) + n * B n * cos (n * θ)) :=
    fun θ => ((hasDerivAt_const θ α).add (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
      (angular n (A n) (B n) θ).const_mul (r ^ n))).deriv
  have uθθ : HasDerivAt
      (fun θ => 0 + ∑ n ∈ Finset.range N, r ^ n * (-n * A n * sin (n * θ) + n * B n * cos (n * θ)))
      (0 + ∑ n ∈ Finset.range N,
        r ^ n * (n * (-n * A n) * cos (n * θ) + -n * (n * B n) * sin (n * θ))) θ :=
    (hasDerivAt_const θ (0 : ℝ)).add (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
      (angular2 n (A n) (B n) θ).const_mul (r ^ n))
  simp_rw [ur, uθ]
  rw [urr.deriv, uθθ.deriv, zero_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  linear_combination (n * (A n * cos (n * θ) + B n * sin (n * θ))) * euler_pow n r

/-- Na borda `r = 1` sobra a série de Fourier do dado `f`. -/
theorem disco_borda (α : ℝ) (A B : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    disco α A B N 1 θ = α + ∑ n ∈ Finset.range N, (A n * cos (n * θ) + B n * sin (n * θ)) := by
  simp [disco]

end EDP.Laplace
