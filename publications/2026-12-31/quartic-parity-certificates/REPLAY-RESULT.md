# Fresh fixed-certificate replay / 固定证书复验结果

All three referenced verifier entrypoints completed with exit code 0 and every assertion enabled. The five Python source files are unchanged from the original independently checked literal certificates. The local degree-four ring module and common-self verifier are byte-identical between the respective two manuscripts.

A fresh run was performed with Python's no-bytecode/no-site options and a runtime audit hook rejecting network operations, process creation and file writes or mutations. Static inspection found imports limited to the local two ring modules and the Python standard-library modules functools, itertools, collections and operator. There are no network endpoints, credentials, file inputs, filesystem writes, external command execution, installed third-party dependencies, or user data. The run left all seven original staging files unmodified.

- Four-dimensional zero-mass two-port certificate: 400 interpolation checks, 1536 transfer-table cells, all 256 original-slot cells for Qaa mod 2 and half-self/mixed mod 4 PASS.
- Four-dimensional shared-three local certificate: 400 interpolation checks, 1536 transfer-table cells, all 256 original-slot cells PASS, shared triple self transfer even.
- Six-dimensional common-self basis: 3136 interpolation checks; all 1296 original-slot self checks; five fixed targets each passing all 1296 actual transfer/half-self/mixed checks. Explicit exterior basis [0x7ff, 0x1377, 0x22ed, 0x4a65]; dual alternating rank distribution {0: 1, 2: 2, 4: 5, 6: 8}.

These are exact finite witness checks, not a complete formal proof of either article.

## 中文

三个引用入口在断言启用的情况下全部正常退出（0）。五个 Python 源文件保持固定证书原字节不变。静态检查仅依赖标准库数学工具和本地环模块；本次复验通过运行时 audit hook 禁止网络、子进程、文件写入或修改，并启用不生成字节码、不加载 site 包模式。没有外部数据、凭据或命令执行。原有七个文件复验前后校验和一致。

两种四维局部证书各 400 次插值检查、1536 个传递表格、256 个原槽格通过；六维共同 self 证书 3136 次插值检查、1296 个 self 格以及五个固定目标各 1296 个格全部通过。此处只核对有限证书，不能替代整个论文的数学证明或同行评审。

