# EDP

Resoluções de Equações Diferenciais Parciais passo a passo. Os notebooks resolvem
com SymPy e as provas em Lean 4 + Mathlib confirmam que cada solução satisfaz a EDP.

- `src/edp/`: código Python que os notebooks importam (`parsing`, `caracteristicas`,
  `onda`, `calor`, `laplace`, `verificacao`, `graficos`). Corrigir um bug aqui corrige todos os notebooks.
- `notebooks/`: um notebook por método. Cada exemplo segue o roteiro enunciado →
  método → resolução → verificação por substituição → gráfico → prova em Lean.
- `lean/`: as provas. O Lean não procura a solução, só prova que ela funciona.

Cada exemplo tem o mesmo nome (`Ex01`, `Ex02`...) no notebook e no arquivo Lean. A numeração
recomeça em cada capítulo. Em onda, calor e Laplace, um arquivo geral (`DAlembert.lean`,
`SeparacaoVariaveis.lean`) prova o método, e cada `ExNN_*.lean` o aplica ao exemplo do notebook.

## Índice

### Primeira ordem

| Exemplo | EDP | Notebook | Prova |
|---|---|---|---|
| Ex01 | Transporte $u_t + c u_x = 0$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | [Ex01_Transporte](lean/EDP/PrimeiraOrdem/Ex01_Transporte.lean) |
| Ex02 | $3u_x - 4u_y = x^2$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | [Ex02_CoeficientesConstantes](lean/EDP/PrimeiraOrdem/Ex02_CoeficientesConstantes.lean) |
| Ex03 | $-y u_x + x u_y = 4xy$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | [Ex03_Rotacao](lean/EDP/PrimeiraOrdem/Ex03_Rotacao.lean) |
| Ex04 | $5u_x - 4u_y = x^3 + 1 + 2e^{3y}$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | [Ex04_TermoExponencial](lean/EDP/PrimeiraOrdem/Ex04_TermoExponencial.lean) |
| Ex05 | $u_y = x^2 + y^2$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | [Ex05_SoUy](lean/EDP/PrimeiraOrdem/Ex05_SoUy.lean) |
| Ex06 | $u_x - 3u_y = \sin x + \cos y$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | [Ex06_LadoDireitoTrigonometrico](lean/EDP/PrimeiraOrdem/Ex06_LadoDireitoTrigonometrico.lean) |
| Ex07 | $u_x - a u_y = e^{mx}\cos(by)$ | [lineares](notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb) | [Ex07_ParametrosSimbolicos](lean/EDP/PrimeiraOrdem/Ex07_ParametrosSimbolicos.lean) |
| Ex08 | Burgers $u u_x + u_y = 0$ | [quasilineares](notebooks/01_primeira_ordem/02_quasilineares.ipynb) | [Ex08_Burgers](lean/EDP/PrimeiraOrdem/Ex08_Burgers.lean) |
| Ex09 | $u_x + u_y = u^2$ | [quasilineares](notebooks/01_primeira_ordem/02_quasilineares.ipynb) | [Ex09_TermoNaoLinear](lean/EDP/PrimeiraOrdem/Ex09_TermoNaoLinear.lean) |
| Ex10 | $x u_x + y u_y = u$ | [quasilineares](notebooks/01_primeira_ordem/02_quasilineares.ipynb) | [Ex10_LinearComTermoU](lean/EDP/PrimeiraOrdem/Ex10_LinearComTermoU.lean) |
| Ex11 | $u u_x + u_y = 1$ | [quasilineares](notebooks/01_primeira_ordem/02_quasilineares.ipynb) | [Ex11_SistemaAcoplado](lean/EDP/PrimeiraOrdem/Ex11_SistemaAcoplado.lean) |

### Onda

| Exemplo | EDP | Notebook | Prova |
|---|---|---|---|
| Ex01 | $u_{tt} = c^2 u_{xx}$, fórmula geral | [d'Alembert](notebooks/02_onda/01_dalembert.ipynb) | [Ex01_FormulaGeral](lean/EDP/Onda/Ex01_FormulaGeral.lean) |
| Ex02 | $f = \sin x$, $g = 0$, $c = 2$ | [d'Alembert](notebooks/02_onda/01_dalembert.ipynb) | [Ex02_CordaRepouso](lean/EDP/Onda/Ex02_CordaRepouso.lean) |
| Ex03 | $f = 0$, $g = \cos x$, $c = 1$ | [d'Alembert](notebooks/02_onda/01_dalembert.ipynb) | [Ex03_VelocidadeInicial](lean/EDP/Onda/Ex03_VelocidadeInicial.lean) |
| Ex04 | $f = e^{-x^2}$, $g = 0$, $c = 1$ | [d'Alembert](notebooks/02_onda/01_dalembert.ipynb) | [Ex04_PulsoDividido](lean/EDP/Onda/Ex04_PulsoDividido.lean) |

### Calor

| Exemplo | EDP | Notebook | Prova |
|---|---|---|---|
| Ex01 | $u_t = u_{xx}$, $u = 0$ nos extremos, $f = \sin \pi x + \tfrac12 \sin 3\pi x$ | [separação de variáveis](notebooks/03_calor/01_separacao_variaveis.ipynb) | [Ex01_DoisModos](lean/EDP/Calor/Ex01_DoisModos.lean) |
| Ex02 | $u_t = u_{xx}$, $u = 0$ nos extremos, $f = x - x^2$ | [separação de variáveis](notebooks/03_calor/01_separacao_variaveis.ipynb) | [Ex02_PerfilParabolico](lean/EDP/Calor/Ex02_PerfilParabolico.lean) |
| Ex03 | $u_t = u_{xx}$, barra isolada, $f = x$ | [separação de variáveis](notebooks/03_calor/01_separacao_variaveis.ipynb) | [Ex03_BarraIsolada](lean/EDP/Calor/Ex03_BarraIsolada.lean) |
| Ex04 | $u_t = u_{xx}$, $u(0) = 0$, $u(1) = 1$, $f = 0$ | [separação de variáveis](notebooks/03_calor/01_separacao_variaveis.ipynb) | [Ex04_TemperaturasDiferentes](lean/EDP/Calor/Ex04_TemperaturasDiferentes.lean) |

### Laplace

| Exemplo | EDP | Notebook | Prova |
|---|---|---|---|
| Ex01 | $\Delta u = 0$ em $[0,1]^2$, $u(x, 1) = \sin \pi x$ | [separação de variáveis](notebooks/04_laplace/01_separacao_variaveis.ipynb) | [Ex01_RetanguloUmModo](lean/EDP/Laplace/Ex01_RetanguloUmModo.lean) |
| Ex02 | $\Delta u = 0$ em $[0,1]^2$, $u(x, 1) = x - x^2$ | [separação de variáveis](notebooks/04_laplace/01_separacao_variaveis.ipynb) | [Ex02_RetanguloParabolico](lean/EDP/Laplace/Ex02_RetanguloParabolico.lean) |
| Ex03 | $\Delta u = 0$ no disco, $u(1, \theta) = \cos 2\theta$ | [separação de variáveis](notebooks/04_laplace/01_separacao_variaveis.ipynb) | [Ex03_DiscoUmModo](lean/EDP/Laplace/Ex03_DiscoUmModo.lean) |
| Ex04 | $\Delta u = 0$ no disco, $u(1, \theta) = \theta^2$ | [separação de variáveis](notebooks/04_laplace/01_separacao_variaveis.ipynb) | [Ex04_DiscoTheta2](lean/EDP/Laplace/Ex04_DiscoTheta2.lean) |

[00_introducao_sympy](notebooks/00_introducao_sympy.ipynb) apresenta `parse_latex`,
`dsolve` e sistemas de EDOs.

## Como rodar

```sh
python3.12 -m venv .venv && . .venv/bin/activate   # Python 3.12 ou mais novo
pip install -r requirements.txt   # instala também o pacote edp (-e .)
jupyter lab notebooks/
```

Provas (precisa do [elan](https://github.com/leanprover/elan) e de ~7 GB para o cache do Mathlib):

```sh
cd lean
lake exe cache get
lake build
```

A CI (`.github/workflows/ci.yml`) executa todos os notebooks e roda `lake build --wfail`
a cada push, então um `sorry` esquecido falha o build.

## Licença

[MIT](LICENSE).
