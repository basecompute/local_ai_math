#!/usr/bin/env python3
"""Figure for Zelinsky's conjecture (2002): refactorable numbers by residue class mod 30.

    python3 scripts/make_zelinsky.py          -> assets/zelinsky.svg
    (PNG: render the SVG at 1400x620, e.g. with headless Chrome at device scale 2)

(a) Polar plot: integer n sits on the ray of its residue class n mod 30, at radius proportional to sqrt(n).
    Each ray is one arithmetic progression a, a+30, a+60, ...; dots are refactorable numbers (tau(n) | n).
(b) Number of refactorable n <= 40,000 in each residue class (log scale).
The class 25 (mod 30) is highlighted: its only refactorable member below 40,000 is 625.
"""
import math, os

N, M, HILITE = 40000, 30, 25
W, H = 1400, 620
FONT = "STIX Two Text, Times New Roman, Times, serif"
INK, GRID, MUTED, BLUE = "#1a1a1a", "#d4d4d4", "#7a7a7a", "#1f63c4"

tau = [0] * (N + 1)
for d in range(1, N + 1):
    for k in range(d, N + 1, d):
        tau[k] += 1
ref = [n for n in range(1, N + 1) if n % tau[n] == 0]
count = [0] * M
for n in ref:
    count[n % M] += 1
hl_terms = [n for n in ref if n % M == HILITE]

o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
     f'font-family="{FONT}" fill="{INK}">',
     f'<rect width="{W}" height="{H}" fill="#ffffff"/>']

# ---------------- (a) polar residue plot
CX, CY, R0, RMAX = 330, 330, 10, 250
PHI = -math.pi / 2                      # residue 0 at the top, increasing clockwise


def at(res, r):
    a = 2 * math.pi * res / M + PHI
    return CX + r * math.cos(a), CY + r * math.sin(a)


def rad(n):
    return R0 + (RMAX - R0) * math.sqrt(n / N)


o.append(f'<text x="40" y="44" font-size="22" font-weight="bold">(a)</text>')
for g in (10000, 20000, 30000, 40000):
    o.append(f'<circle cx="{CX}" cy="{CY}" r="{rad(g):.1f}" fill="none" stroke="{GRID}" stroke-width="0.8" '
             f'stroke-dasharray="3 3"/>')
for res in range(M):
    x1, y1 = at(res, R0)
    x2, y2 = at(res, RMAX)
    hl = res == HILITE
    o.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
             f'stroke="{BLUE if hl else GRID}" stroke-width="{1.6 if hl else 0.8}"/>')
    lx, ly = at(res, RMAX + 17)
    col = BLUE if hl else (INK if count[res] else MUTED)
    o.append(f'<text x="{lx:.1f}" y="{ly + 5:.1f}" font-size="14" text-anchor="middle" fill="{col}">{res}</text>')
# ring labels along the gap between residues 0 and 1
for g, lab in ((10000, "10⁴"), (20000, "2·10⁴"), (30000, "3·10⁴")):
    x, y = at(0.5, rad(g))
    o.append(f'<text x="{x + 3:.1f}" y="{y - 3:.1f}" font-size="11.5" fill="{MUTED}">{lab}</text>')
for n in ref:
    if n % M == HILITE:
        continue
    x, y = at(n % M, rad(n))
    o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="1.5" fill="{INK}"/>')
for n in hl_terms:
    x, y = at(HILITE, rad(n))
    o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.6" fill="{BLUE}"/>')
    o.append(f'<text x="{x - 10:.1f}" y="{y + 18:.1f}" font-size="14" text-anchor="middle" fill="{BLUE}">{n}</text>')

# ---------------- (b) counts per residue class, log scale
X0, X1, Y0, Y1 = 790, 1360, 70, 520            # plot box: left, right, top, bottom
LO, HI = 0.5, 1000.0


def ly(v):
    return Y1 - (Y1 - Y0) * (math.log10(v) - math.log10(LO)) / (math.log10(HI) - math.log10(LO))


o.append(f'<text x="700" y="44" font-size="22" font-weight="bold">(b)</text>')
for t in (1, 10, 100, 1000):
    y = ly(t)
    o.append(f'<line x1="{X0}" y1="{y:.1f}" x2="{X1}" y2="{y:.1f}" stroke="{GRID}" stroke-width="0.8"/>')
    o.append(f'<line x1="{X0 - 5}" y1="{y:.1f}" x2="{X0}" y2="{y:.1f}" stroke="{INK}" stroke-width="1"/>')
    o.append(f'<text x="{X0 - 9}" y="{y + 5:.1f}" font-size="14" text-anchor="end">{t:,}</text>')
o.append(f'<path d="M{X0},{Y0} V{Y1} H{X1}" fill="none" stroke="{INK}" stroke-width="1"/>')
slot = (X1 - X0) / M
bw = slot * 0.7
for res in range(M):
    xc = X0 + slot * (res + 0.5)
    o.append(f'<line x1="{xc:.1f}" y1="{Y1}" x2="{xc:.1f}" y2="{Y1 + 4}" stroke="{INK}" stroke-width="1"/>')
    if res % 2 == 0 or res == HILITE:
        o.append(f'<text x="{xc:.1f}" y="{Y1 + 20}" font-size="13" text-anchor="middle" '
                 f'fill="{BLUE if res == HILITE else INK}">{res}</text>')
    c = count[res]
    if c:
        y = ly(c)
        col = BLUE if res == HILITE else "#8c8c8c"
        o.append(f'<rect x="{xc - bw / 2:.1f}" y="{y:.1f}" width="{bw:.1f}" height="{Y1 - y:.1f}" fill="{col}"/>')
xc = X0 + slot * (HILITE + 0.5)
o.append(f'<text x="{xc:.1f}" y="{ly(1) - 10:.1f}" font-size="14" text-anchor="middle" fill="{BLUE}">625</text>')
o.append(f'<text x="{(X0 + X1) / 2:.1f}" y="{Y1 + 50}" font-size="16" text-anchor="middle">'
         f'residue class <tspan font-style="italic">a</tspan> (mod {M})</text>')
o.append(f'<text transform="translate({X0 - 52},{(Y0 + Y1) / 2:.1f}) rotate(-90)" font-size="16" '
         f'text-anchor="middle">refactorable <tspan font-style="italic">n</tspan> ≤ {N:,} with '
         f'<tspan font-style="italic">n</tspan> ≡ <tspan font-style="italic">a</tspan></text>')
o.append("</svg>")

out = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "assets", "zelinsky.svg")
open(out, "w", encoding="utf-8").write("\n".join(o) + "\n")
print(out, len(ref), hl_terms)
