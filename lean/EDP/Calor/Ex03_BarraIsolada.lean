module

public import EDP.Calor.SeparacaoVariaveis
public import Mathlib.Tactic.Ring

/-! # Ex03 - Barra isolada

Resolução: `notebooks/03_calor/01_separacao_variaveis.ipynb`, Ex03.

`u_t = u_xx` em `[0, 1]`, `u_x = 0` nos extremos, `f = x`. A solução do notebook é
a série de cossenos com média `1/2`, `a_n = nπ` e `b_n = 2((-1)ⁿ - 1)/(n²π²)`,
truncada em 9 modos (`n < 10`; o termo `n = 0` é nulo).
-/

open Real

public section

namespace EDP.Calor

/-- Coeficientes de cosseno de `x`. -/
noncomputable def ex03b (n : ℕ) : ℝ := 2 * ((-1) ^ n - 1) / (n ^ 2 * π ^ 2)

theorem ex03_calor (x t : ℝ) :
    deriv (fun t => serieCosseno 1 (1 / 2) (fun n => n * π) ex03b 10 x t) t
      = 1 * deriv (fun x => deriv (fun x => serieCosseno 1 (1 / 2) (fun n => n * π) ex03b 10 x t) x) x :=
  serieCosseno_calor 1 (1 / 2) _ ex03b 10 x t

theorem ex03_fluxo_esquerda (t : ℝ) :
    deriv (fun x => serieCosseno 1 (1 / 2) (fun n => n * π) ex03b 10 x t) 0 = 0 :=
  serieCosseno_fluxo_esquerda 1 (1 / 2) _ ex03b 10 t

theorem ex03_fluxo_direita (t : ℝ) :
    deriv (fun x => serieCosseno 1 (1 / 2) (fun n => n * π) ex03b 10 x t) 1 = 0 :=
  serieCosseno_fluxo_direita 1 (1 / 2) (fun n => n * π) ex03b 10 (L := 1) (fun n => mul_one _) t

end EDP.Calor
