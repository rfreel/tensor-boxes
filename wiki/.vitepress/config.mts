import { defineConfig } from 'vitepress'
import { withMermaid } from 'vitepress-plugin-mermaid'

const pages = [
  { text: 'Overview', link: '/' },
  { text: 'Getting started', link: '/getting-started' },
  { text: 'Architecture', link: '/architecture' },
  { text: 'Verification', link: '/verification' },
  { text: 'Onboarding', link: '/onboarding' },
]

export default withMermaid(defineConfig({
  title: 'Tensor Boxes',
  description: 'Experiments, proofs, and verification',
  appearance: 'dark',
  mermaid: { theme: 'dark', securityLevel: 'strict' },
  themeConfig: { sidebar: pages, search: { provider: 'local' } },
}))
