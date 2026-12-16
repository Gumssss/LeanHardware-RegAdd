# Reg A+B=C · 从一句需求到 Lean 证明

**结论**　按本例约定，实际 Verilog 经 Yosys 和 v2lean 导入后，Lean 已证明每个上升沿更新后的 C 等于规定值，所有非复位沿的结果依次等于事务级加法结果。把加法改成减法后，Lean 用同一份规格证明错误电路违反要求。[本轮通过记录](PASS.txt) · [证明源码](05_proof/Alignment.lean) · [三路波形数值](06_trace/demo.csv)

## 团队快速开始

有仓库读取权限后，在 GitHub 的 **Code** 菜单复制仓库地址。已下载源码的同学直接在项目根目录执行最后两行。

```bash
git clone "在这里粘贴仓库地址" LeanHardware-RegAdd
cd LeanHardware-RegAdd
bash scripts/setup.sh
bash run.sh
```

- **系统** 支持 Apple Silicon Mac、Linux x86_64 和 x86_64 Windows 上的 Ubuntu WSL2。WSL2 建议放在 Linux 家目录中。预留约 8 GB，首次运行需访问 GitHub。
- **准备** 需要 Bash、Git、curl、tar、shasum 和 Python 3.11 以上版本。也可以预装 uv，让脚本查找或安装 Python 3.12。推荐安装 zstd，缺少时脚本通过 Python venv 和 pip 安装解压库。
- **Ubuntu 24.04** 可先执行 `sudo apt-get update && sudo apt-get install -y git curl tar libdigest-sha-perl python3 zstd`。使用 Homebrew 的 Mac 可执行 `brew install git uv zstd`。
- **安装** [setup.sh](scripts/setup.sh) 下载 Lean 4.29.0 和 OSS CAD Suite 2025-03-18，核对 SHA-256 后解压到 `.tools/`。已有对应工具的用户可以通过 PATH 提供工具，直接运行 [run.sh](run.sh)。
- **运行** [prepare.sh](prepare.sh) 从 [LeanHardware 固定提交](https://github.com/hkust-zhiyao/LeanHardware/tree/eeb562f8443da693dda0511b36f0bfd155055aa1) 获取并构建上游框架。首次运行后仅需执行 `bash run.sh`。无需 API Key 或商业 EDA 许可证。

终端最后出现 `PASS: frozen specification, RTL refinement, transaction trace, roundtrip, simulation, negative control` 表示全部通过。每轮独立输出到终端打印的 `runs/reg_add.XXXXXX/` 目录。重点查看 `05_proof/axioms.log`、`06_trace/summary.log` 和 `07_counterexample/reject.log`。失败时先看终端报错，上游构建日志在 `.build/lake.log`。

仓库根目录的 01 至 07 是源码和示例结果。每次运行都会重新导入 Verilog 并编译证明。工具、缓存、机器相关的命令记录和编译产物只保存在本地。GitHub Actions 的 [Verify RegAdd](.github/workflows/verify.yml) 会在推送和拉取请求时运行，还可手动触发。若有意修改规格或电路，请复核并同步更新示例结果、哈希和参考轨迹。

[图解报告](报告.md) · [证明逐行讲解](05_proof/AlignmentExplained.lean) · [带注释的导入示例](04_import/good/ImportedExplained.lean)

## 先看一个上升沿

假设上一拍写入了 8。现在 rst=0，A=15，B=1。在上升沿之前，C 仍是 8。组合逻辑先算出 16，4 位连线只保留低四位 0000。上升沿把 0 写进寄存器，随后输出 C 变成 0。下表第 3 行就是这次更新。

| 上升沿 | rst | A | B | 沿前 C | LeanSpec 沿后 | LeanRTL 沿后 | Verilog 沿后 | 含义 |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 1 | 3 | 5 | 无约束 | 0 | 0 | 0 | 复位优先 |
| 2 | 0 | 3 | 5 | 0 | 8 | 8 | 8 | 普通加法 |
| 3 | 0 | 15 | 1 | 8 | 0 | 0 | 0 | 舍弃进位 |
| 4 | 0 | 9 | 14 | 0 | 7 | 7 | 7 | 23 mod 16 = 7 |
| 5 | 1 | 3 | 5 | 7 | 0 | 0 | 0 | 从非零值同步清零 |
| 6 | 0 | 2 | 4 | 0 | 6 | 6 | 6 | 复位后继续工作 |
| 7 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 零也会被正常写入 |

周期级保留每一行，沿后序列是 [0, 8, 0, 7, 0, 6, 0]。事务级只按 rst 去掉第 1、5 行，得到 [8, 0, 7, 6, 0]。第 3 和第 7 行是真正的加法事务，结果为零也必须保留。

## 逐步检查输入和输出

| 步骤 | 输入 | 执行内容 | 实际输出 |
|---|---|---|---|
| 1　原始需求 | [Reg A+B=C](01_intent/original.txt) | 固定 4 位演示范围，构造寄存与组合、截断与饱和两组候选，保留复位行为缺口 | [候选 LeanSpec 与集合查询](02_spec/Diagnosis.lean) |
| 2　诊断 | 候选规则、旧 C、输入和观察时刻 | LeanSpec 的 queryDifference 查分歧，queryFreedom 查缺失 | [见证日志](02_spec/diagnosis.log)显示沿前 0 与 8、溢出 0 与 15、复位未定时允许 0 到 15 |
| 3　澄清并冻结 | [问题、假设及理由](01_intent/decisions.md) | 本例选输出寄存、模 16、同步高有效复位。冻结后复位只允许 0 | [澄清 NL](01_intent/clarified.txt) · [周期与事务 LeanSpec](02_spec/FrozenSpec.lean) · [哈希](02_spec/frozen.sha256) |
| 4　生成 Verilog | 同一份澄清 NL | 编写一个 posedge 过程和两条非阻塞赋值 | [reg_add.v](03_rtl/reg_add.v) |
| 5　导入 LeanRTL | 上一步的原始 Verilog 字节 | [Yosys 前端脚本](04_import/good/frontend.ys)生成 RTLIL，作者的 v2lean 转成 Lean 数据结构 | [RTLIL](04_import/good/import.rtlil.json) · [Imported.lean](04_import/good/Imported.lean) · [端口与源码哈希](04_import/good/report.json) |
| 6　精化证明 | 冻结的 spec 和实际导入的 V2LeanImported.impl | 用作者的 FrozenRefinement.Certificate 逐项证明，Lean 内核检查 | [Alignment.lean](05_proof/Alignment.lean) · [公理审计](05_proof/axioms.log) |
| 7　交叉验证 | [共同输入，每行 rst A B](06_trace/inputs.txt) | [Lean 执行器](06_trace/Trace.lean)、[Icarus 测试台](06_trace/tb.v)和[比较脚本](06_trace/compare.py) | [全部 519 拍](06_trace/all.csv) · [汇总](06_trace/summary.log) |
| 8　反例 | [只改运算符的 RTL](07_counterexample/wrong.v) 和同一份冻结规格 | 独立导入并证明精化命题的否定 | [错误电路](07_counterexample/bad/Imported.lean) · [反例证明](07_counterexample/Reject.lean) · [输出](07_counterexample/reject.log) |

## 最重要的一步 · LeanRTL 和 LeanSpec 如何对齐

### 先确定比较对象

LeanSpec 的状态 q 表示规格要求 C 具有的值。首次上升沿前用 none 表示尚无要求。之后每个时钟沿写入 some 值。规格用自然数加法再转换为四位数，定理 add_mod 验证它等于对 16 取模。handoff 对任意旧值、输入、时刻和候选观测值证明，冻结关系允许的观测恰好是可执行模型要求的观测。[规格与交接证明](02_spec/FrozenSpec.lean)

实际导入文件把输出寄存器命名为 r0。下列四行是对导入 AST 的等价简写。w0、w1 是组合连线，只有 r0 跨拍保存值。[实际导入模型](04_import/good/Imported.lean)

```text
w0       = A + B           // 四位加法
w1       = rst ? 0 : w0    // 复位优先
r0_next  = w1              // 正沿写入
C        = r0              // 对外输出
```

在 Lean 中把两个模型接起来的入口是以下命题。cycle 让每个输入对应一个有效时钟沿。规格提供输入端口和采样方式，状态更新和输出都取自导入的 impl。

```lean
theorem rtl_to_cycle : Refines spec (cycle spec V2LeanImported.impl) :=
  certificate.refines
```

### 再证明状态、更新和输出三件事

| 证明义务 | 要回答的问题 | 这里怎么证 |
|---|---|---|
| Φ / related | 两个名字不同的状态何时表示同一件事？ | q 为 some c 时要求 c 等于寄存器表中 r0 的低四位。只有初始 none 允许任意值 |
| INIT / init_relation | 上电时是否已经满足 Φ？ | 规格对首沿前输出放宽约束，导入模型 emitInit=false，上电取任意 4 位值都满足 |
| STEP / step_relation | 走过同一个沿后，Φ 是否继续成立？ | register_law 展开真实电路。rst=1 时 w1=0。rst=0 时用 BitVec.toNat_add 将四位向量加法化为自然数加法模 16。两条路径都得到 readC(r′)=next(i) |
| OBSERVE / observe_relation | 端口接线和位宽是否也正确？ | port_law 直接展开导入模型，得到唯一输出为名为 C 的 4 位 r0。结合 Φ 证明输出列表逐项满足规格 |
| 任意有限轨迹 / rtl_to_cycle | 单步成立如何推广到任意多拍？ | 作者的 Certificate.refines 对输入列表归纳。空列表直接成立；每拍先用 OBSERVE 验当前输出，再用 STEP 建立下一拍的 Φ |
| 沿后与事务 / after_edge、rtl_to_transaction | 最后一个沿写入的结果是否也检查？ | after_edge 在更新后再次读真实 C。rtl_to_transaction 递归执行实际电路，逐笔读取 r0，证明与 transactions 完全相同 |

本例没有使能，每拍都会覆盖 r0，所以 STEP 对任意旧寄存器值都能成立。旧状态关系在 OBSERVE 中确实用到了。若加上 enable 并规定禁用时保持原值，STEP 的保持分支也需要使用旧状态对应关系。[逐行证明](05_proof/Alignment.lean) · [上游 Certificate 与归纳定理](https://github.com/hkust-zhiyao/LeanHardware/blob/eeb562f8443da693dda0511b36f0bfd155055aa1/method/stage2/refinement/lean/FrozenRefinement.lean)

### 为什么有时看起来差一拍

上游 SpecIR 和 FrozenRefinement 都先读输出再更新。第 2 行读到的是第 1 个沿写入的 0，第 2 个沿后才写入 8，所以 8 会在第 3 行沿前出现。after_edge 单独覆盖最后一次写入，即使没有下一行输入也能验证。第 1 个沿前，规格标 x 表示允许任意值，LeanRTL 演示选择 9，Icarus 显示 x 表示未初始化。脚本比较了所有 519 个沿后输出和从第 2 行开始的 518 个沿前输出。[原始 Lean 轨迹](06_trace/lean.log) · [原始 Icarus 轨迹](06_trace/iverilog.log)

### 用一个错误证明检验目标

保持规格不动，将 C <= A + B 改为 C <= A - B。依次输入复位、3 和 5、再给一拍观察。正确值为 8，错误电路算出 (3−5) mod 16 = 14。第 2 个沿后已经出错，第 3 行沿前读到差异。Reject.lean 假设错误电路满足 Refines，代入该序列得到 8 = 14，推出矛盾。Lean 检查通过了这个否定命题。[反例及公理输出](07_counterexample/reject.log)

## 复现范围与重跑

原始需求只有 `Reg A+B=C`。位宽、复位、溢出、观察时刻均为本例假设。本轮由 Codex 编写候选、冻结规格、Verilog 和证明，并根据 Lean 反馈修订证明。沿用了官方 LeanSpec、SpecIR、v2lean 和 FrozenRefinement。作者的自动化示例驱动专用于无状态单比特 MUX，本例使用自写的时序适配与重跑脚本。没有调用论文指定的外部模型会话，也没有真实设计者问答。脚本重放已写好的源文件，实际重新生成两个电路模型并重新检查证明。

硬件范围为单时钟、理想上升沿、二值数据。519 拍覆盖全部 512 种单拍输入组合，轨迹证明对任意有限长度成立。证明的起点是导入的 Lean 电路和冻结的形式化规格。另把同一个 LeanRTL [导出](04_import/Export.lean)为 [Verilog](04_import/roundtrip.v)，使用本地 Yosys equiv_simple 做往返检查，4 个输出位全部通过。[等价性日志](04_import/roundtrip.log) 记录这项独立检查。论文使用的 Cadence Jasper SEC 未运行。

[运行脚本](run.sh) · [源码哈希](sources.sha256) · [版本](versions.txt) · [官方仓库](https://github.com/hkust-zhiyao/LeanHardware)
