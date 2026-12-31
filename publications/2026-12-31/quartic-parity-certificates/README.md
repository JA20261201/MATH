# Fixed quartic parity certificate checks / 固定四阶奇偶证书复验

English first. These five Python source files are the self-contained, exact local checks for the finite certificates cited by **Complete quartic exterior parity lifting in six small-factor dimensions** and **Shared-spectator gluing for quartic arithmetic exterior parity lifting**. The two ring modules implement exact arithmetic modulo four in the indicated unramified extensions; the three verifiers check only the fixed literal mathematical witnesses.

## How to run (Python 3.9+)

From this directory, without installing any third-party package:

```sh
python3 -B -S verify_common_self_basis.py
python3 -B -S verify_fixed_zero_mass4_polynomial.py
python3 -B -S verify_fixed_shared_three_local.py
```

On a system where the command is named `python`, replace `python3` with `python`. Do not use optimization (`-O`), since the checks use Python assertions. The `-B` flag prevents bytecode cache writes and `-S` omits site packages. The two local ring modules must remain in this same directory. Nothing needs a network connection, credentials, external data, solver or installation. These scripts perform fixed exact arithmetic and print the results to stdout. They are not a search method.

Expected final checkpoints: the six-dimensional verifier checks the five displayed witnesses (1296 original cells per check) and prints the explicit exterior basis and rank distribution. The two four-dimensional local verifiers check 256 original cells each and print PASS for half-self/mixed congruences and base-ring integrality. These finite checks support the literal certificates; they do not independently verify the full proofs or all parameters/precisions of the papers.

These materials were prepared primarily with generative AI. They have not undergone human peer review or formal proof certification.

## 中文使用说明

本目录是上述六维四阶外代数奇偶提升和共享旁观星拼接两篇研究稿所引用的固定有限证书复验文件。五个 Python 源文件全部自包含：两个本地模四精确算术模块、三个固定见证检查器，无第三方包、网络、外部数据或求解器。使用 Python 3.9 或更新版本，在本目录按上面的三个命令运行。不得开启 `-O`，否则断言会被关闭；`-B` 禁止生成缓存，`-S` 禁止加载 site 包。

程序只在内存中执行数学运算并将结果打印到标准输出。六维检查五个固定证书，每次 1296 个原槽格；两种四维局部证书各核 256 个原槽格。通过应出现 PASS 和固定外代数基/秩分布。这里只复验论文列出的有限证书，不代表整个定理、所有参数或所有精度获程序化证明。研究以 AI 为主，未经人工同行评审，不作形式化证明认证声明。
