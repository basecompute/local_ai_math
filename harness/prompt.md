You are solving a mathematics problem by writing a Lean 4 proof. Everything you need is in the current directory.

1. Read PROBLEM.md first. It has the original statement and the exact Lean target. Upstream.lean contains the definitions the statement uses.
2. Work only inside this directory. Do not use the internet, and do not look for existing solutions anywhere on disk.
3. Experiment in scratch files kept in the current directory (not /tmp), and compile them with `./lean scratch.lean`. You can use `#check`, `example`, `exact?` and `#eval` freely in scratch files.
4. Write your final proof in Solution.lean. If the statement is false, write `theorem OMA.disproof : ¬ (type_of% @...)` instead, as PROBLEM.md describes.
5. When you believe the proof is complete, run `./check`. If it prints a rejection, read the error, fix the proof and run `./check` again.

You are done only when `./check` prints ACCEPTED. Never use `sorry`, `admit`, `axiom` or `native_decide` in Solution.lean.
