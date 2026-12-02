import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.component'],
	description: 'An animate directive on svelte:component is rejected with component_invalid_directive',
	kind: 'compile-error',
	error: { code: 'component_invalid_directive' }
});
