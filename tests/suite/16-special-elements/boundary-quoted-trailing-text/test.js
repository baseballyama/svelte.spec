import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.invalid-attribute-value'],
	description: 'A quoted value with an expression and trailing text is not a single expression',
	kind: 'compile-error',
	error: { code: 'svelte_boundary_invalid_attribute_value' }
});
