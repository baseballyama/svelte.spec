import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.custom-renderer-value"],
	description: "A customRenderer attribute whose value mixes text and expression tags is rejected",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: true } },
	error: { code: 'svelte_options_invalid_attribute_value' }
});
