# 社区复现记录

[开发机 v2 验收记录](v2-2026-11-29.md) 收录维护者在已有缓存的环境中执行的检查。独立复现者可以使用同一版本的源码和锁定的工具链，从头构建并增加自己的报告。

1. 从[项目仓库](https://github.com/Visio-Vanitas/buchstab-switching)取得本版源码，记录完整提交 SHA、操作系统、可用内存和 CPU 配额。
2. 在 `k2/` 下运行[构建与验收命令](../README.md)。保存实际命令、退出码、耗时、是否使用缓存，以及 `AxiomsCheckK2.lean` 和 `quick_verify.py` 的输出。
3. 在公理输出中核对两个入口 `BuchstabSwitchingK2.chen_above_4e18_pure_grh` 和 `BuchstabSwitchingK2.all_even_one_plus_two_pure_grh`。两者预期均列出 `propext`、`Classical.choice`、`Quot.sound`。
4. 参考[报告格式](TEMPLATE.md)提交独立记录，包括成功和失败的检查。[提交复现记录](https://github.com/Visio-Vanitas/buchstab-switching/pulls)

## 对完整导出执行外部核验

Lean v4.36.0 的工具链 `bin/` 含导出器、paranoid 版 Lean 检查器及其他类型检查器。在 `k2/` 下完成源代码构建后可运行以下命令。全偶数定理的完整导出超过 5 GB，请为导出和检查保留足够的内存与磁盘空间。

```sh
TOOLCHAIN_BIN="$(lean --print-prefix)/bin"
lake env "$TOOLCHAIN_BIN/leanexport" BuchstabSwitchingK2.AllEvenOnePlusTwo -- \
  BuchstabSwitchingK2.all_even_one_plus_two_pure_grh > all-even.ndjson
sha256sum all-even.ndjson
"$TOOLCHAIN_BIN/leanchecker-paranoid" --from-export all-even.ndjson
"$TOOLCHAIN_BIN/lean4lean" --import all-even.ndjson
cat > nanoda-v2.json <<'JSON'
{"export_file_path":"all-even.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":2,"nat_extension":true,"string_extension":true,"pp_to_stdout":true,"print_success_message":true}
JSON
"$TOOLCHAIN_BIN/nanoda_bin" nanoda-v2.json
```

每个检查器分别保存退出码与判词。若任务仍在运行、遇到资源限制、拒绝导出或尚未执行，报告中应给出对应状态；只在检查器明确接受且正常退出时记录通过。
