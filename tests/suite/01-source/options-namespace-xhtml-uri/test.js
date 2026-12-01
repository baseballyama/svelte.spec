import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.namespace-value"],
	description: "The XHTML namespace URI is not accepted",
	kind: 'compile-error',
	error: { code: "svelte_options_invalid_attribute_value" }
});
