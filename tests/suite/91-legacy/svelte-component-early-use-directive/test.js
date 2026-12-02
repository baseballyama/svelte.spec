import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.early.directive'],
	description: 'A use: directive on svelte:component is rejected',
	kind: 'compile-error',
	error: { code: 'component_invalid_directive' }
});
