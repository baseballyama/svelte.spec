import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.ce.tagname'],
	description: 'When a key is written twice, the first property counts: a later valid tag does not help',
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: 'svelte_options_invalid_tagname' }
});
