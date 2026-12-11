"""Equação do calor u_t = k u_xx numa barra [0, L]: separação de variáveis e Fourier."""
from sympy import S, Symbol, cos, exp, integrate, pi, sin

from .parsing import le, t, x
from .verificacao import e_zero

n = Symbol('n', integer=True, positive=True)


def seno_fourier(f, L, m=n):
    """b_m = 2/L ∫_0^L f(x) sin(mπx/L) dx, com f em SymPy na variável x."""
    return S(2)/L*integrate(f*sin(m*pi*x/L), (x, 0, L))


def cosseno_fourier(f, L, m=n):
    """a_m = 2/L ∫_0^L f(x) cos(mπx/L) dx. a_0/2 é a média de f."""
    return S(2)/L*integrate(f*cos(m*pi*x/L), (x, 0, L))


def calor_dirichlet(f, k, L, N, T0=0, T1=0):
    """u com u(0, t) = T0, u(L, t) = T1 e u(x, 0) = f (LaTeX em x), usando N modos:

    u = v + Σ b_m e^{-k(mπ/L)² t} sin(mπx/L), com v = T0 + (T1 - T0) x/L o estado
    estacionário e b_m os coeficientes de seno de f - v.
    """
    f = le(f)
    v = T0 + (T1 - T0)*x/L
    return v + sum(seno_fourier(f - v, L, m)*exp(-k*(m*pi/L)**2*t)*sin(m*pi*x/L) for m in range(1, N + 1))


def calor_neumann(f, k, L, N):
    """u com u_x(0, t) = u_x(L, t) = 0 (barra isolada) e u(x, 0) = f, usando N modos:

    u = a_0/2 + Σ a_m e^{-k(mπ/L)² t} cos(mπx/L).
    """
    f = le(f)
    return cosseno_fourier(f, L, 0)/2 \
        + sum(cosseno_fourier(f, L, m)*exp(-k*(m*pi/L)**2*t)*cos(m*pi*x/L) for m in range(1, N + 1))


def verifica_calor(u, k, L, contorno='dirichlet', T0=0, T1=0, f=None):
    """True se u resolve u_t = k u_xx com as condições de contorno e, com f (LaTeX),
    também u(x, 0) = f. contorno: 'dirichlet' (u = T0, T1 nos extremos) ou
    'neumann' (u_x = 0 nos extremos)."""
    if not e_zero(u.diff(t) - k*u.diff(x, 2)):
        return False
    if contorno == 'dirichlet':
        bordas = [u.subs(x, 0) - T0, u.subs(x, L) - T1]
    else:
        bordas = [u.diff(x).subs(x, 0), u.diff(x).subs(x, L)]
    if f is not None:
        bordas.append(u.subs(t, 0) - le(f))
    return all(e_zero(b) for b in bordas)
