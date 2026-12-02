import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.ignore'],
	description: 'The svelte-ignore comment before the style element also applies in legacy mode',
	kind: 'compile',
	warnings: []
});
