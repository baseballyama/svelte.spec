import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.early.directive'],
	description: 'svelte:component accepts the same directives as a component element',
	kind: 'compile-error',
	error: { code: 'component_invalid_directive' }
});
