# Four-bit mixed-precision OLS3 certificate

**Read [the proof and scope](Four-Bit-OLS3.md).** Original written/certificate result; not end-to-end Lean, not peer reviewed. Ternary OLS3, no CP integrality assumption. For $v_2(d)=1$, $8\mid Q$, the lower bound is 12; at $d=2$ deletion attains it. At $(d,Q)=(2,8)$ any two cuts cost exactly 10 and all three cost 12. At $Q=4$ the separate companion six-product witness attains the lower cost 9. The last coordinate convention is equivalent to the alternative convention by negation.

**Reproduce from scratch:** `sh replay.sh` on a 64-bit Linux computer with Python 3 and a C++17 compiler with 128-bit integer support (e.g. GCC or Clang). The script compiles from source, reconstructs every component shape, cross-checks all results and verifies the exact witness. A temporary directory retains the generated intermediate data. No binary executables, giant input data, network calls or external libraries are needed.

| File | Role |
|---|---|
| [Four-Bit-OLS3.md](Four-Bit-OLS3.md) | Theorem, exact hypotheses, all-symmetry transport, local lemma, exhaustive search proof, limitations and comparison |
| [exhaust.cpp](exhaust.cpp) | Generate underlying graphs, orientations, loops, magnitudes, sign gauges and local losses |
| [assemble.cpp](assemble.cpp) | Assemble disjoint components, restore labelings, test other cuts |
| [all_labels.cpp](all_labels.cpp) | Independently expand all 9! labelings and rebuild the 3 cuts by projection matching |
| [witness.py](witness.py) | Rational ranks of the one-correction two-cut witness and the six-product upper construction; check all six permutations of cuts |
| [replay.sh](replay.sh) | Clean, end-to-end replay and exact comparison with the fixed outputs |
| [census.log](census.log), [complete.txt](complete.txt) | Generated component counts and the assembled local forms with cut filters |
| [forms.txt](forms.txt) | 14 compact first-cut form rows; entry encodes $2(9r+c)+w-1$, $w=1,2$ |
| [all-labels.txt](all-labels.txt), [witness.txt](witness.txt) | Independent all-label overlap counts and exact witness outputs |
| [SHA256SUMS](SHA256SUMS) | File integrity manifest |

**中文。** 运行 `sh replay.sh` 即可从零重建全部枚举、逐项比对输出，并核验同一整数张量的三个切口秩。文件均为源码、论文说明或小型文本日志。这里只修改研究补充材料，不替代已有仓库许可、作者信息或公开优先权验证。
