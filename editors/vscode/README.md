# C-style Lean for VS Code

Highlights the C in Lean files that use [cstyle-lean](https://github.com/reutermj/cstyle-lean) with
the colours a theme gives C. It adds to the Lean 4 extension, which highlights everything else.

It finds C by its shape: a declaration starting in the first column, or `c!(...)`. A name is taken
for a type where C allows nothing else, as in `blob b` or `blob_map *cas`, and one in capitals for a
constant.

To install it after a change:

```sh
npx @vscode/vsce package && code --install-extension cstyle-lean-*.vsix
```
