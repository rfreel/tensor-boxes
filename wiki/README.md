# Deep Wiki setup

[Read the wiki](./index.md) on GitHub, or preview the VitePress site locally.

The launcher loads the complete, unmodified Microsoft Deep Wiki plugin from [microsoft/skills at 97ff8659](https://github.com/microsoft/skills/tree/97ff865966d669c47be27703977f30df64d3533b/.github/plugins/deep-wiki)
with its MIT license. It loads the plugin into a temporary directory because the repository guard reserves every path named `agents.md`, including the upstream slash command. The launcher does not change that guard or install anything globally. Adding it to Git does not
register slash commands in ChatGPT or Codex.

## Run the upstream plugin

Use an authenticated GitHub Copilot CLI. Start it from the repository root
in a disposable branch or checkout:

```sh
./tools/deep-wiki.sh
```

Run `./tools/deep-wiki.sh plugin list` to check plugin discovery without signing in.
Use `/deep-wiki:ask` for a read-only smoke test. Use
`/deep-wiki:generate` to regenerate in the disposable checkout. Give it
the repository URL `https://github.com/rfreel/tensor-boxes` and cite the
source commit rather than a mutable branch. Bring back only reviewed wiki
output. Do not carry back generated agent instructions, CI or deploy
workflows, or changes to proof or verifier files. The starter wiki is not
the full upstream generation output.

## Preview

```sh
cd wiki
npm ci
npm run build
npm run dev
```

This is a repository-local VitePress wiki, not GitHub's separate Wiki or
GitHub Pages. Nothing publishes or synchronizes it automatically.
