import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.ignore'],
	description: 'A svelte-ignore comment also applies to the style element if top-level scripts stand between them',
	kind: 'compile',
	warnings: []
});
