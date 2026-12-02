import { defineTest } from '#harness';

export default defineTest({
	spec: ['style.component'],
	description: 'A style: directive on svelte:component is component_invalid_directive',
	kind: 'compile-error',
	error: { code: 'component_invalid_directive' }
});
