import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.component'],
	description: 'An out: directive on svelte:self (inside a block, where svelte:self is allowed) is component_invalid_directive',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'component_invalid_directive' }
});
