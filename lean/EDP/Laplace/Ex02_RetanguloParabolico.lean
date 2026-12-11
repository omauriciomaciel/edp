module

public import EDP.Laplace.SeparacaoVariaveis
public import Mathlib.Tactic.Ring

/-! # Ex02 - Retângulo com perfil parabólico

Resolução: `notebooks/04_laplace/01_separacao_variaveis.ipynb`, Ex02.

`Δu = 0` em `[0, 1]²`, `u(x, 1) = x - x²` e `u = 0` nos outros lados. A solução do
notebook é a série do retângulo com `a_n = nπ` e `c_n = b_n/sinh(nπ)`, com
`b_n = 4(1 - (-1)ⁿ)/(n³π³)` os coeficientes de seno de `x - x²`, truncada em 9 modos
(`n < 10`; o termo `n = 0` é nulo).
-/

open Real

public section

namespace EDP.Laplace

noncomputable def ex02c (n : ℕ) : ℝ := 4 * (1 - (-1) ^ n) / (n ^ 3 * π ^ 3) / sinh (n * π)

theorem ex02_laplace (x y : ℝ) :
    deriv (fun x => deriv (fun x => retangulo (fun n => n * π) ex02c 10 x y) x) x
      + deriv (fun y => deriv (fun y => retangulo (fun n => n * π) ex02c 10 x y) y) y = 0 :=
  retangulo_laplace _ ex02c 10 x y

theorem ex02_esquerda (y : ℝ) : retangulo (fun n => n * π) ex02c 10 0 y = 0 :=
  retangulo_esquerda _ ex02c 10 y

theorem ex02_direita (y : ℝ) : retangulo (fun n => n * π) ex02c 10 1 y = 0 :=
  retangulo_direita (fun n => n * π) ex02c 10 (L := 1) (fun n => mul_one _) y

theorem ex02_base (x : ℝ) : retangulo (fun n => n * π) ex02c 10 x 0 = 0 :=
  retangulo_base _ ex02c 10 x

end EDP.Laplace
