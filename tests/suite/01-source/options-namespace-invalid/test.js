import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.namespace-value"],
	description: "An unknown namespace",
	kind: 'compile-error',
	error: { code: "svelte_options_invalid_attribute_value" }
});
