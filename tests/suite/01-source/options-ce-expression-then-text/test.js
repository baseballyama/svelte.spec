import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.ce.non-object'],
	description: 'A quoted value that starts with an expression tag is judged by that expression, not as a text value',
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: 'svelte_options_invalid_customelement' }
});
