import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.namespace-value"],
	description: "The namespace value is case-sensitive: \"SVG\" is rejected",
	kind: 'compile-error',
	error: { code: "svelte_options_invalid_attribute_value" }
});
