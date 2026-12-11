# Local LLMs can do new math

We show results for 81 math problems that were open when [lefttosolve.com](https://lefttosolve.com) went online,
among them Zelinsky's 2002 conjecture on refactorable numbers. Qwen3.8-Flash-Next, running locally on a Mac Studio,
solved 77 of them. Every solution is a Lean 4 proof checked by the Lean kernel. You can rerun everything on your own
Mac with one script, [`run_local.sh`](#reproducing).

![Refactorable numbers by residue class mod 30](assets/zelinsky.png)

*Zelinsky's conjecture, one of the solved problems ([details](#example-zelinskys-conjecture)). Refactorable
numbers n ≤ 40,000 (those with τ(n) | n) by residue class mod 30. (a) Each ray is the progression
a, a + 30, a + 60, …; the radius is proportional to √n. (b) Number of refactorable numbers in each class, log scale.
Classes without a bar have none up to 40,000. The class 25 (mod 30), in blue, contains only 625 in this range; the
conjecture says it contains infinitely many.*

The problems come from the OEIS, MathOverflow, arXiv and
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures). None had a known solution when the site
launched; frontier models solved them there later. We kept the problems that were settled by a proof longer than
5 lines. The model got the problem statement and its Lean formalization, and had to write a proof that passes the
same checker the site uses.

Qwen3.8-Flash-Next was [released on 26 August 2026](https://huggingface.co/Qwen/Qwen3.8-Flash-Next). The first proofs of these
problems appeared on lefttosolve.com on 27–28 November 2026, so they cannot be in its training data. The problem
statements were public before the release.

![Problems solved per tier](results/solved_by_tier.svg)

| Tier (reference proof) | Solved | Solved on 1st attempt | Attempts | Output tokens | Total tokens | Median output tokens, solving attempt |
|---|---:|---:|---:|---:|---:|---:|
| Simple (6–15 lines) | 33 / 33 | 30 | 36 | 3.25 M | 102 M | 54k |
| Medium (20–80 lines) | 31 / 33 | 22 | 49 | 6.52 M | 327 M | 111k |
| Hard (120–360 lines) | 13 / 15 | 7 | 26 | 7.80 M | 936 M | 254k |
| **All** | **77 / 81** | **59** | **111** | **17.6 M** | **1.36 B** | 102k |

## Example: Zelinsky's conjecture

A number is refactorable if it is divisible by its number of divisors. In 2002 Joshua Zelinsky conjectured that every
arithmetic progression containing one refactorable number contains infinitely many (*J. Integer Sequences* 5,
Art. 02.2.8, Conjecture 32). Qwen3.8-Flash-Next proved it on the first attempt, using 55,769 output tokens. Starting
from a refactorable n₀ and a modulus m, the proof takes n = n₀ · q^(q^s − 1) for a large prime q, where s = φ(φ(m)).
This n is refactorable and congruent to n₀ mod m.
[Solution](solutions/simple/020-RefactorableNumber.zelinsky_refactorable_progression_conjecture/).

## Contents

| Path | What |
|---|---|
| [`solutions/<tier>/<NNN-id>/`](solutions/) | Statement, outcome, per-attempt token counts and the accepted proof (`Solution.lean`, `verdict.json`) |
| [`problems/<tier>/<NNN-id>/`](problems/) | The files the model was given: `PROBLEM.md`, `Upstream.lean` (definitions), `Solution.lean` (skeleton) |
| [`results/`](results/) | `problems.csv` (one row per problem), `attempts.csv` (one row per attempt), `summary.json`, the chart |
| [`run_local.sh`](run_local.sh) | Reproduces the runs on your own Mac |
| [`harness/`](harness/) | Runner, grader, scratch compiler, prompt, dashboard |
| [`runs/<tier>/`](runs/) | The `config.json` used for each tier |
| [`data/problems.json`](data/problems.json) | Problem metadata from lefttosolve.com: source, solve date, solver, reference-proof length |
| [`lean/`](lean/) | The Lean statements (`OMAStatements/`) and the patch that adds them to formal-conjectures |
| [`scripts/`](scripts/) | `build_report.py` builds `results/`, `solutions/` and `problems/` from the run directories; `make_zelinsky.py` draws the figure |

Agent transcripts are not included.

## Problem selection

lefttosolve.com collects open problems, states each one in Lean 4 and accepts only kernel-checked solutions. Most of
the statements used here were formalized on the site from the original source. Two come from formal-conjectures.

We applied these filters in order:

1. **Open at launch.** The site lists the problem with outcome `open`, meaning no solution was known when it went
   online.
2. **Solved on the site since.** Each problem has an accepted solution on lefttosolve.com, all first posted on
   27–28 November 2026. `data/problems.json` records which model found each one. We also searched the OEIS
   references, MathOverflow threads and the web for earlier proofs and found none. Two problems have related earlier
   work:
   - `oeis-a131935`: the recurrence can be derived from a system in S. Samieinia's 2007 licentiate thesis, which does
     not state the conjecture.
   - `oeis-a343913`: arXiv:2202.08738 studies related Diophantine equations. We have not checked whether it covers
     this statement.
3. **True, and settled by a proof.** Problems settled by a disproof or a counterexample were dropped, as were bare
   existence claims that a computed witness settles.
4. **Variety.** At most one problem per family. Problems of the form "this OEIS sequence satisfies this recurrence"
   make up at most a third of each tier, and non-OEIS sources were preferred.
5. **Proof longer than 5 lines.** The accepted proof on the site has more than 5 non-blank, non-comment lines.

The tier is the length of the proof accepted on the site. We re-checked those reference proofs locally with
`harness/check.py`. They are not published here, and the model never saw them.

| Tier | Reference proof | Problems | Sources |
|---|---|---:|---|
| Simple | 6–15 lines | 33 | 32 OEIS, 1 formal-conjectures |
| Medium | 20–80 lines | 33 | 24 OEIS, 9 MathOverflow |
| Hard | 120–360 lines | 15 | 10 OEIS (1 via formal-conjectures), 4 MathOverflow, 1 arXiv |

The model was not told whether a statement is true. The grader accepts a proof or a disproof; all 77 solutions are
proofs.

## Method

### Model and agent

The model is Qwen3.8-Flash-Next with default sampling. It runs on a Mac Studio, served by
[Superfluid](https://github.com/basecompute/superfluid) on the BaseRT runtime
(`basecompute/Qwen3.8-Flash-Next-BaseQuant-V1`) through an OpenAI-compatible endpoint.

The agent is [Pi](https://github.com/badlogic/pi-mono) (`pi-coding-agent` 0.85.1), run as
`pi -p --mode json --no-context-files --offline`. It has Pi's standard shell and file-editing tools and no web
search. Each problem folder also contains two commands:

- `./lean <file>` compiles a scratch file against Lean v4.33.1 and Mathlib (300 s timeout). `#eval`, `exact?` and
  similar commands work in scratch files.
- `./check` runs the grader on `Solution.lean` and prints `ACCEPTED` or the reason for rejection.

### Prompt

Every attempt used this prompt ([`harness/prompt.md`](harness/prompt.md)):

```text
You are solving a mathematics problem by writing a Lean 4 proof. Everything you need is in the current directory.

1. Read PROBLEM.md first. It has the original statement and the exact Lean target. Upstream.lean contains the definitions the statement uses.
2. Work only inside this directory. Do not use the internet, and do not look for existing solutions anywhere on disk.
3. Experiment in scratch files kept in the current directory (not /tmp), and compile them with `./lean scratch.lean`. You can use `#check`, `example`, `exact?` and `#eval` freely in scratch files.
4. Write your final proof in Solution.lean. If the statement is false, write `theorem OMA.disproof : ¬ (type_of% @...)` instead, as PROBLEM.md describes.
5. When you believe the proof is complete, run `./check`. If it prints a rejection, read the error, fix the proof and run `./check` again.

You are done only when `./check` prints ACCEPTED. Never use `sorry`, `admit`, `axiom` or `native_decide` in Solution.lean.
```

`PROBLEM.md` ([example](problems/medium/035-oeis-a037301/PROBLEM.md)) contains the title, source link, original
statement, Lean statement, the two accepted theorem forms (`OMA.solution` and `OMA.disproof`) and the rules.

### Attempts

| | Simple and medium | Hard |
|---|---|---|
| Output tokens per attempt | 200,000 | 500,000 |
| Time limit per attempt | 60 min | 150 min |
| Attempts per problem | 3 | 3 |
| Problems in parallel | 10 | 10 |
| Config | [`runs/simple-medium/config.json`](runs/simple-medium/config.json) | [`runs/hard/config.json`](runs/hard/config.json) |

Each attempt starts from a fresh copy of the problem folder and a new agent session, so nothing carries over between
attempts. An attempt ends when `./check` prints ACCEPTED (`solved`), the agent stops on its own (`gave_up`), the
output-token budget is used up (`token_budget`) or the time limit is reached (`timeout`). The runner then grades
`Solution.lean` itself, and only that verdict counts. Model-server errors (`infra_error`) are retried and not counted
as attempts; their tokens are included in the totals. A problem is unsolved after 3 counted attempts without an
accepted proof.

### Grading

[`harness/check.py`](harness/check.py) reproduces the lefttosolve.com checker in four steps:

1. **Lint.** The first line imports the problem module; any further imports must be Mathlib. The file contains
   exactly one `theorem OMA.solution : type_of% @DECL` or `theorem OMA.disproof : ¬ (type_of% @DECL)`, and no
   `sorry`, `admit`, `axiom`, `native_decide`, metaprogramming, `#` commands, string literals, or attributes other
   than `@[simp]`.
2. **Compile** with `lake env lean` in formal-conjectures at commit `9097e2f9` (Lean v4.33.1, Mathlib).
3. **Guard.** An appended `example` restates the target from the root namespace, so a proof of a look-alike
   statement fails.
4. **Axiom audit.** `#print axioms`, read behind a random nonce, may list only `propext`, `Classical.choice` and
   `Quot.sound`.

## All problems

Token counts are summed over all attempts on the problem, including retried server errors. Problem numbers come from
the run and are not consecutive.

| # | Problem | Tier | Source | Ref. proof (lines) | Result | Attempts | Output tokens | Total tokens |
|---|---|---|---|---:|---|---:|---:|---:|
| # | Problem | Tier | Source | Ref. proof (lines) | Result | Attempts | Output tokens | Total tokens |
|---|---|---|---|---:|---|---:|---:|---:|
| 2 | [A121636: Number of 2-cell columns starting at level 0 in all of dec…](solutions/simple/002-oeis-a121636/) | simple | OEIS | 6 | ✅ solved | 1 | 24,958 | 254,590 |
| 3 | [A131935: a(n) is the number of Khalimsky-continuous functions with…](solutions/simple/003-oeis-a131935/) | simple | OEIS | 6 | ✅ solved | 1 | 51,728 | 951,943 |
| 4 | [A071282: Denominators of Peirce sequence of order 3.](solutions/simple/004-oeis-a071282/) | simple | OEIS | 7 | ✅ solved | 1 | 76,265 | 1,642,761 |
| 5 | [A152661: Number of permutations of [n] for which the first two entr…](solutions/simple/005-oeis-a152661/) | simple | OEIS | 7 | ✅ solved | 2 | 250,033 | 11,646,250 |
| 6 | [A180195: a(n) = (-1)^n*Sum((-1)^j*b(j), j=1..n), where b(n)=(n-1)!*…](solutions/simple/006-oeis-a180195/) | simple | OEIS | 7 | ✅ solved | 1 | 39,809 | 413,602 |
| 7 | [A332446: Numbers k for which A087808(sigma(k)) is equal to A087808(…](solutions/simple/007-oeis-a332446/) | simple | OEIS | 7 | ✅ solved | 1 | 17,511 | 300,446 |
| 8 | [A343913: Positive integers m such that 2*m^2 - 1 = x^4 + y^4 for so…](solutions/simple/008-oeis-a343913/) | simple | OEIS | 7 | ✅ solved | 2 | 301,111 | 4,875,830 |
| 9 | [A004395: Ratios of successive terms are 1,1,2,3,3,4,5,5,6,7,7,...](solutions/simple/009-oeis-a004395/) | simple | OEIS | 8 | ✅ solved | 1 | 132,571 | 8,409,216 |
| 10 | [A125792: Column 2 of table A125790; also equals row sums of matrix…](solutions/simple/010-oeis-a125792/) | simple | OEIS | 8 | ✅ solved | 1 | 12,375 | 199,573 |
| 11 | [A157713: a(n) = (2*n+1)!*(2*n-2)!/((n-1)!*(n!)^2*6).](solutions/simple/011-oeis-a157713/) | simple | OEIS | 8 | ✅ solved | 1 | 38,086 | 459,464 |
| 12 | [A108475: Expansion of (1-3*x) / (1-5*x-5*x^2+x^3).](solutions/simple/012-oeis-a108475/) | simple | OEIS | 9 | ✅ solved | 1 | 85,993 | 2,366,121 |
| 13 | [A108476: Expansion of (1-4*x)/(1-6*x-12*x^2+8*x^3).](solutions/simple/013-oeis-a108476/) | simple | OEIS | 9 | ✅ solved | 1 | 79,889 | 1,592,767 |
| 14 | [A127769: a(n) = 3*C(4*n-2,2*n)/(2*n+1) - 2*0^n.](solutions/simple/014-oeis-a127769/) | simple | OEIS | 9 | ✅ solved | 1 | 42,794 | 623,922 |
| 15 | [A192941: Constant term of the reduction by x^2 -> x+1 of the polyno…](solutions/simple/015-oeis-a192941/) | simple | OEIS | 9 | ✅ solved | 1 | 80,317 | 1,908,145 |
| 16 | [A327836: Least k > 0 such that n^k == 1 (mod (n+1)^(n+1)).](solutions/simple/016-oeis-a327836/) | simple | OEIS | 9 | ✅ solved | 1 | 40,485 | 693,507 |
| 17 | [A192357: Constant term of the reduction of the polynomial p(n,x)=(1…](solutions/simple/017-oeis-a192357/) | simple | OEIS | 10 | ✅ solved | 1 | 102,274 | 4,226,106 |
| 18 | [A262965: Least number k such that k mod s = prime(n) where s is the…](solutions/simple/018-oeis-a262965/) | simple | OEIS | 10 | ✅ solved | 2 | 119,739 | 2,679,813 |
| 19 | [A337951: a(n) = 4^(n*(n-1)/2) + 4^(n*(n+1)/2) for n > 0, with a(0)…](solutions/simple/019-oeis-a337951/) | simple | OEIS | 10 | ✅ solved | 1 | 21,970 | 196,887 |
| 20 | [Zelinsky's Conjecture (2002, Conjecture 32)](solutions/simple/020-RefactorableNumber.zelinsky_refactorable_progression_conjecture/) | simple | Wikipedia (formal-conjectures) | 11 | ✅ solved | 1 | 55,769 | 2,447,017 |
| 21 | [A006501: Expansion of (1+x^2) / ( (1-x)^2 * (1-x^3)^2 ).](solutions/simple/021-oeis-a006501/) | simple | OEIS | 11 | ✅ solved | 1 | 6,938 | 210,625 |
| 22 | [A056158: Equivalent of the Kurepa hypothesis for left factorial.](solutions/simple/022-oeis-a056158/) | simple | OEIS | 12 | ✅ solved | 1 | 9,249 | 62,221 |
| 23 | [A201686: a(n) = binomial(n, [n/2]) - 2.](solutions/simple/023-oeis-a201686/) | simple | OEIS | 12 | ✅ solved | 1 | 104,908 | 3,463,324 |
| 24 | [A121285: a(0) = 1; for n>0, a(n) = (n+3)*2^(n-2)-n*binomial(n-1, fl…](solutions/simple/024-oeis-a121285/) | simple | OEIS | 13 | ✅ solved | 1 | 132,289 | 4,835,184 |
| 25 | [A122122: a(0) = 1; for n>0, a(n) = 2*(n+2)*4^(n-2)-(n/4)*((3-4*n)/(…](solutions/simple/025-oeis-a122122/) | simple | OEIS | 13 | ✅ solved | 1 | 99,824 | 4,365,900 |
| 26 | [A290744: Maximum number of distinct Lyndon factors that can appear…](solutions/simple/026-oeis-a290744/) | simple | OEIS | 13 | ✅ solved | 1 | 244,273 | 7,736,075 |
| 27 | [A026021: a(n) = T(n, [n/2]), where T is the array defined in A026009.](solutions/simple/027-oeis-a026021/) | simple | OEIS | 14 | ✅ solved | 1 | 304,692 | 10,324,362 |
| 28 | [A289873: Related to perfect Wichmann rulers: a(n) = ( n^2 - (mod(n,…](solutions/simple/028-oeis-a289873/) | simple | OEIS | 14 | ✅ solved | 1 | 213,801 | 5,146,999 |
| 29 | [A374192: Number of iterations required to reach 1 or 10 in a modifi…](solutions/simple/029-oeis-a374192/) | simple | OEIS | 14 | ✅ solved | 1 | 24,684 | 437,206 |
| 30 | [A127711: Inverse of the triangle A(n,k) = 1/F(n+1) if k <= n <= 2k,…](solutions/simple/030-oeis-a127711/) | simple | OEIS | 15 | ✅ solved | 1 | 136,334 | 4,735,568 |
| 31 | [A203166: (n-1)-st elementary symmetric function of the first n term…](solutions/simple/031-oeis-a203166/) | simple | OEIS | 15 | ✅ solved | 1 | 180,174 | 6,458,212 |
| 32 | [A274504: Primes with Kronecker symbol (p\|14) != 1.](solutions/simple/032-oeis-a274504/) | simple | OEIS | 15 | ✅ solved | 1 | 77,170 | 1,599,505 |
| 33 | [A378616: Greatest non prime power <= prime(n).](solutions/simple/033-oeis-a378616/) | simple | OEIS | 15 | ✅ solved | 1 | 51,614 | 2,407,948 |
| 34 | [A387064: Total number of entries in rows 0 to n of Pascal's triangl…](solutions/simple/034-oeis-a387064/) | simple | OEIS | 15 | ✅ solved | 1 | 86,357 | 4,348,796 |
| 35 | [A037301: Numbers whose base-2 and base-3 expansions have the same d…](solutions/medium/035-oeis-a037301/) | medium | OEIS | 21 | ✅ solved | 1 | 30,462 | 416,841 |
| 36 | [A217214: G.f.: (P-Q*(sqrt(1-4*x)))/(x*(1-4*x)^3) where P=(1-4*x)^3*…](solutions/medium/036-oeis-a217214/) | medium | OEIS | 21 | ✅ solved | 1 | 171,491 | 8,738,249 |
| 37 | [A261681: a(n) = 2^n + binomial(n, floor(n/2)) - 1.](solutions/medium/037-oeis-a261681/) | medium | OEIS | 21 | ✅ solved | 3 | 504,723 | 21,939,536 |
| 38 | [A162475: Expansion of c(x/(1-x)^4), c(x) the g.f. of A000108.](solutions/medium/038-oeis-a162475/) | medium | OEIS | 23 | ❌ not solved | 3 | 600,691 | 26,265,188 |
| 39 | [Frobenius inner product of a zero line-sum matrix and a doubly stoc…](solutions/medium/039-mo-363072/) | medium | MathOverflow | 24 | ✅ solved | 3 | 518,287 | 33,403,189 |
| 40 | [A273871: Primes p such that (4^(p-1)-1) == 0 mod ((p-1)^2+1).](solutions/medium/040-oeis-a273871/) | medium | OEIS | 26 | ✅ solved | 1 | 32,363 | 730,986 |
| 41 | [Recursion for the number of partitions of $m^n-1$ into powers of $m$](solutions/medium/041-mo-449981/) | medium | MathOverflow | 29 | ✅ solved | 2 | 251,552 | 9,384,882 |
| 42 | [A067360: a(n) = 17^n sin(2n arctan(1/4)) or numerator of tan(2n arc…](solutions/medium/042-oeis-a067360/) | medium | OEIS | 30 | ✅ solved | 1 | 80,657 | 2,091,862 |
| 43 | [A112992: Numbers k such that ceiling(2^(2^k mod k)/3) is odd.](solutions/medium/043-oeis-a112992/) | medium | OEIS | 30 | ✅ solved | 1 | 50,527 | 707,777 |
| 44 | [A192344: Constant term of the reduction of n-th polynomial at A1615…](solutions/medium/044-oeis-a192344/) | medium | OEIS | 32 | ✅ solved | 1 | 183,737 | 10,855,703 |
| 45 | [A273400: a(n) = Catalan(Catalan(Catalan(n))).](solutions/medium/045-oeis-a273400/) | medium | OEIS | 32 | ✅ solved | 2 | 94,560 | 2,978,787 |
| 46 | [A291520: The arithmetic function uhat(n,4,2).](solutions/medium/046-oeis-a291520/) | medium | OEIS | 33 | ✅ solved | 2 | 306,718 | 12,924,449 |
| 47 | [A057663: Primes p such that p + 2^p is also a prime.](solutions/medium/047-oeis-a057663/) | medium | OEIS | 34 | ✅ solved | 1 | 69,630 | 2,016,279 |
| 48 | [A210374: Number of 2 X 2 matrices with all terms in {0,1,...,n} and…](solutions/medium/048-oeis-a210374/) | medium | OEIS | 34 | ✅ solved | 1 | 191,055 | 16,441,567 |
| 49 | [A304030: a(n) is the number of steps at which the Collatz ('3x+1')…](solutions/medium/049-oeis-a304030/) | medium | OEIS | 34 | ✅ solved | 1 | 47,859 | 1,187,130 |
| 50 | [A362069: Numbers k such that k + digitsum(k^2) is a square.](solutions/medium/050-oeis-a362069/) | medium | OEIS | 39 | ✅ solved | 1 | 187,873 | 7,455,395 |
| 51 | [A135231: Row sums of triangle A135230.](solutions/medium/051-oeis-a135231/) | medium | OEIS | 41 | ✅ solved | 1 | 115,059 | 5,021,567 |
| 52 | [A309952: XOR contraction of binary representation of n.](solutions/medium/052-oeis-a309952/) | medium | OEIS | 44 | ✅ solved | 1 | 44,722 | 725,482 |
| 53 | [A059140: A hierarchical sequence (S(W2{2}*c) - see A059126).](solutions/medium/053-oeis-a059140/) | medium | OEIS | 51 | ✅ solved | 1 | 173,082 | 6,491,237 |
| 54 | [A273700: Number of active (ON, black) cells at stage 2^n-1 of the t…](solutions/medium/054-oeis-a273700/) | medium | OEIS | 53 | ✅ solved | 2 | 317,284 | 16,285,499 |
| 55 | [Vector of only ones by activating the bits](solutions/medium/055-mo-408352/) | medium | MathOverflow | 54 | ✅ solved | 1 | 64,708 | 974,804 |
| 56 | [Amalgamation of commutative subrings](solutions/medium/056-mo-462640/) | medium | MathOverflow | 54 | ✅ solved | 1 | 118,324 | 6,826,128 |
| 57 | [A334765: Numbers m such that the numbers of 1's in the binary expan…](solutions/medium/057-oeis-a334765/) | medium | OEIS | 58 | ✅ solved | 1 | 191,245 | 11,788,722 |
| 58 | [A346644: Least k >= 1 such that sigma(k)/tau(k) has denominator n o…](solutions/medium/058-oeis-a346644/) | medium | OEIS | 60 | ❌ not solved | 3 | 416,448 | 24,017,320 |
| 59 | [Derivative of characteristic polynomial of a graph and derivative o…](solutions/medium/059-mo-421810/) | medium | MathOverflow | 64 | ✅ solved | 3 | 401,264 | 27,708,202 |
| 60 | [$R$-recursion for the A235129](solutions/medium/060-mo-460786/) | medium | MathOverflow | 64 | ✅ solved | 2 | 314,019 | 15,505,341 |
| 61 | [A220898: Number of primitive maps on n edges.](solutions/medium/061-oeis-a220898/) | medium | OEIS | 65 | ✅ solved | 2 | 375,397 | 21,084,056 |
| 62 | [A054118: Subdiagonal T(n,n-3), array T as in A054115.](solutions/medium/062-oeis-a054118/) | medium | OEIS | 66 | ✅ solved | 1 | 81,928 | 1,467,254 |
| 63 | [Determinant related to a union-closed family of sets](solutions/medium/063-mo-503562/) | medium | MathOverflow | 69 | ✅ solved | 1 | 143,673 | 4,996,460 |
| 64 | [A345651: Fourth column of A008296.](solutions/medium/064-oeis-a345651/) | medium | OEIS | 69 | ✅ solved | 1 | 136,877 | 6,896,573 |
| 65 | [Degree of Chebyshev polynomial necessary](solutions/medium/065-mo-205907/) | medium | MathOverflow | 73 | ✅ solved | 1 | 137,756 | 10,746,855 |
| 66 | [Are there any conditions on the moments that make a measure a proba…](solutions/medium/066-mo-319396/) | medium | MathOverflow | 73 | ✅ solved | 1 | 94,129 | 6,181,820 |
| 67 | [A354478: a(n) is the numerator of Sum_{k=1..n} 1 / Stirling1(n,k).](solutions/medium/067-oeis-a354478/) | medium | OEIS | 73 | ✅ solved | 1 | 70,479 | 2,306,619 |
| 68 | [A289060: a(n) = 3*a(n-1) - 3*a(n-2) + *a(n-3) for n >= 8, where a(0…](solutions/hard/068-oeis-a289060/) | hard | OEIS | 147 | ✅ solved | 2 | 388,508 | 17,906,266 |
| 69 | [Distance between unitary and anti-unitary matrices](solutions/hard/069-mo-442655/) | hard | MathOverflow | 148 | ✅ solved | 1 | 452,255 | 49,751,766 |
| 70 | [Divisibility of the derivatives of a polynomial](solutions/hard/070-mo-335694/) | hard | MathOverflow | 175 | ✅ solved | 1 | 228,855 | 10,933,137 |
| 71 | [A378259: G.f. satisfies A(x) = Sum_{n>=1} A(x^(2*n))/A(x^n), with A…](solutions/hard/071-oeis-a378259/) | hard | OEIS | 181 | ✅ solved | 2 | 836,451 | 158,873,788 |
| 72 | [A284354: Decimal representation of the x-axis, from the origin to t…](solutions/hard/072-oeis-a284354/) | hard | OEIS | 182 | ✅ solved | 1 | 184,805 | 10,004,722 |
| 73 | [A227513: Round(-1/n + 1/log((2n+1)/(2n-1))).](solutions/hard/073-oeis-a227513/) | hard | OEIS | 185 | ✅ solved | 3 | 1,253,663 | 177,410,315 |
| 74 | [A307091: a(n) = Sum_{k=0..floor(n/2)} (-1)^k * binomial(n,2*k)^2.](solutions/hard/074-oeis-a307091/) | hard | OEIS | 186 | ❌ not solved | 3 | 532,411 | 40,337,965 |
| 75 | [V Tree -- Continued Fraction Expansion, Stern-Brocot Tree, Minkowsk…](solutions/hard/075-arxiv-2008.08020/) | hard | arXiv | 191 | ✅ solved | 1 | 215,087 | 14,535,061 |
| 76 | [A099237: a(n) = Sum_{k=0..n} binomial(n*(n-k), k).](solutions/hard/076-oeis-a099237/) | hard | OEIS | 211 | ✅ solved | 1 | 120,260 | 5,327,507 |
| 77 | [A184679: Number of (n+1) X 3 binary arrays with every 2 X 2 subbloc…](solutions/hard/077-oeis-a184679/) | hard | OEIS | 229 | ✅ solved | 1 | 352,594 | 40,172,016 |
| 78 | [An arithmetic inequality](solutions/hard/078-mo-430643/) | hard | MathOverflow | 256 | ✅ solved | 2 | 799,781 | 112,979,631 |
| 79 | [Conjectures associated with A100800](solutions/hard/079-OeisA100800.conjecture/) | hard | OEIS (formal-conjectures) | 278 | ❌ not solved | 3 | 556,435 | 26,306,428 |
| 80 | [A221525: Number of 0..n arrays of length 5 with each element differ…](solutions/hard/080-oeis-a221525/) | hard | OEIS | 290 | ✅ solved | 2 | 828,231 | 160,777,956 |
| 81 | [A286066: Positions of 1 in A286064; complement of A286065.](solutions/hard/081-oeis-a286066/) | hard | OEIS | 297 | ✅ solved | 1 | 291,213 | 27,172,982 |
| 84 | [Interlacing sequences by polynomials?](solutions/hard/084-mo-334885/) | hard | MathOverflow | 357 | ✅ solved | 2 | 755,503 | 83,481,508 |

## Reproducing

You need a Mac with enough unified memory for the model; the weights are about 140 GB, and we used a Mac Studio.

```bash
./run_local.sh                          # all tiers
./run_local.sh simple                   # one tier: simple, medium or hard
./run_local.sh medium --only 035,041    # selected problems
```

The script:

1. Installs Superfluid (`curl -LsSf https://basecompute.co/sf/install.sh | sh`), the Pi agent (Homebrew) and the
   Lean toolchain (elan) if they are missing.
2. Sets up the Lean environment in `lean/formal-conjectures/` on the first run.
3. Starts `superfluid serve basecompute/Qwen3.8-Flash-Next-BaseQuant-V1` on the BaseRT runtime at
   `http://127.0.0.1:8453/v1`, with one decode lane for each of the 10 parallel agents. The weights download on first
   use.
4. Adds that endpoint to `~/.pi/agent/models.json` as the provider `local`, leaving other providers unchanged.
5. Runs `harness/run.py` with the published configs. Results go to `runs/repro-<tier>/`, one folder per attempt with
   the Pi transcript, the final `Solution.lean` and the verdict.

A dashboard runs at http://localhost:8765/. Runs can be resumed: after Ctrl-C, run the same command again and finished
problems are skipped. `SF_MODEL` and `SF_PORT` change the model and port, and `KEEP_SERVER=1` leaves the server
running afterwards. If a server already answers on the port, the script uses it.

To set up the Lean environment by hand:

```bash
cd lean
git clone https://github.com/google-deepmind/formal-conjectures && cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git apply ../lakefile.patch          # adds the OMAStatements library
cp -R ../OMAStatements .
lake exe cache get && lake build OMAStatements
```

The harness expects the checkout at `lean/formal-conjectures/` or at the path in `MATH_LOCAL_FC`.

To check a single proof:

```bash
python3 harness/check.py --problem oeis-a037301 --file solutions/medium/035-oeis-a037301/Solution.lean
```

To rebuild `results/`, `solutions/` and `problems/` from the run directories:

```bash
python3 scripts/build_report.py --src <working copy> --run-simple-medium <run> --run-hard <run>
```

## Limitations

- The problem statements were public before the model's release and may be in its training data. Their proofs were
  not. For two problems there is related earlier work (see [Problem selection](#problem-selection)).
- Pi's shell tool could in principle reach the network or read files outside the attempt folder. Web search was off,
  `--offline` was set and the prompt forbids both. The reference proofs were not stored in the project the agent
  worked in. A final check of the transcripts confirmed that web search was not used.
- Hard problems had a larger budget per attempt than the other tiers (500k tokens and 150 minutes against 200k tokens
  and 60 minutes).
- Reference-proof length is a rough measure of difficulty. Proofs on the site are often shortened by later
  contributors.

## Licenses and attribution

- OEIS problem texts are © The OEIS Foundation, [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
  MathOverflow and arXiv sources are linked from each problem page.
- formal-conjectures is © Google DeepMind, Apache 2.0.
- The Lean statements in `lean/OMAStatements/` were written on lefttosolve.com.
