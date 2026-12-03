import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.namespace-value","options.element.namespace-uri"],
	description: "Only the exact SVG namespace URI is accepted",
	kind: 'compile-error',
	error: { code: "svelte_options_invalid_attribute_value" }
});
