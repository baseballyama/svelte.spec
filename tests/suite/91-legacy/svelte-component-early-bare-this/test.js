import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.early.invalid-this'],
	description: 'A this attribute without a value is rejected',
	kind: 'compile-error',
	error: { code: 'svelte_component_invalid_this' }
});
