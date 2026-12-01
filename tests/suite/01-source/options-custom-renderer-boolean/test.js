import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.custom-renderer-value"],
	description: "customRenderer must have a value",
	kind: 'compile-error',
	compileOptions: {"experimental":{"customRenderer":true}},
	error: { code: "svelte_options_invalid_attribute_value" }
});
