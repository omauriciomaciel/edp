module

public import EDP.Basico
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! # Ex04 - Termo exponencial

Resolução: `notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb`, Ex04.

`5u_x - 4u_y = x³ + 1 + 2e^{3y}` com `u(4s, 1 - 5s) = s e^s`. A saída do notebook é
longa. Ela é igual (o notebook confere) à forma

  u = x⁴/20 + x/5 - e^{3y}/6 + G(4x + 5y),

uma solução particular somada a uma função de `4x + 5y`, que é constante nas
características. A curva inicial fixa `G = ex04G`. Aqui se prova que essa `u`
satisfaz a EDP para qualquer `G` derivável, que `ex04G` é derivável e que, com
ela, vale a condição inicial.
-/

open Real

public section

namespace EDP.PrimeiraOrdem

theorem ex04 (G : ℝ → ℝ) (hG : Differentiable ℝ G) (x y : ℝ) :
    5 * deriv (fun x => x ^ 4 / 20 + x / 5 - exp (3 * y) / 6 + G (4 * x + 5 * y)) x
      - 4 * deriv (fun y => x ^ 4 / 20 + x / 5 - exp (3 * y) / 6 + G (4 * x + 5 * y)) y
      = x ^ 3 + 1 + 2 * exp (3 * y) := by
  have p : HasDerivAt (fun x : ℝ => x ^ 4) (((4 : ℕ) : ℝ) * x ^ 3) x := hasDerivAt_pow 4 x
  have hx : HasDerivAt (fun x => x ^ 4 / 20 + x / 5 - exp (3 * y) / 6 + G (4 * x + 5 * y))
      (((4 : ℕ) : ℝ) * x ^ 3 / 20 + 1 / 5 + deriv G (4 * x + 5 * y) * 4) x :=
    (((p.div_const 20).add ((hasDerivAt_id' x).div_const 5)).sub_const (exp (3 * y) / 6)).add
      (hasDerivAt_comp_mul_add hG 4 (5 * y) x)
  have hy : HasDerivAt (fun y => x ^ 4 / 20 + x / 5 - exp (3 * y) / 6 + G (4 * x + 5 * y))
      (-(exp (3 * y) * 3 / 6) + deriv G (4 * x + 5 * y) * 5) y :=
    ((((linear 3 y).exp).div_const 6).const_sub (x ^ 4 / 20 + x / 5)).add
      (hasDerivAt_comp_add_mul hG (4 * x) 5 y)
  rw [hx.deriv, hy.deriv]
  ring

/-- `G(ξ)`: na curva inicial `ξ = 4x + 5y = 5 - 9s`, então `s = (5 - ξ)/9`, e `G`
completa a solução particular até `s e^s`. -/
noncomputable def ex04G (ξ : ℝ) : ℝ :=
  (5 - ξ) / 9 * exp ((5 - ξ) / 9)
    - ((4 * ((5 - ξ) / 9)) ^ 4 / 20 + 4 * ((5 - ξ) / 9) / 5 - exp (3 * (1 - 5 * ((5 - ξ) / 9))) / 6)

theorem ex04G_derivavel : Differentiable ℝ ex04G := by
  unfold ex04G
  fun_prop

theorem ex04_inicial (s : ℝ) :
    (fun x y => x ^ 4 / 20 + x / 5 - exp (3 * y) / 6 + ex04G (4 * x + 5 * y)) (4 * s) (1 - 5 * s)
      = s * exp s := by
  show (4 * s) ^ 4 / 20 + 4 * s / 5 - exp (3 * (1 - 5 * s)) / 6 + ex04G (4 * (4 * s) + 5 * (1 - 5 * s))
    = s * exp s
  have hs : (5 - (4 * (4 * s) + 5 * (1 - 5 * s))) / 9 = s := by ring
  rw [ex04G, hs]
  ring

end EDP.PrimeiraOrdem
