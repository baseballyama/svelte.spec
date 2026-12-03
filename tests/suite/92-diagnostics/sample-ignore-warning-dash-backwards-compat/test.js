import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore', 'a11y.mode-independent'],
	description: 'In legacy mode, dashed a11y codes in svelte-ignore suppress the warnings, alone and together (ported from validator/ignore-warning-dash-backwards-compat)',
	kind: 'compile',
	warnings: []
});
