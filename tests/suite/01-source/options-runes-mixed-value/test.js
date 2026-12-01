import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.boolean"],
	description: "A value of text and an expression tag is not a static value",
	kind: 'compile-error',
	error: { code: "svelte_options_invalid_attribute_value" }
});
