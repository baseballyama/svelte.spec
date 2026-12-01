import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.early.missing-this'],
	description: 'svelte:component without a this attribute is rejected',
	kind: 'compile-error',
	error: { code: 'svelte_component_missing_this' }
});
