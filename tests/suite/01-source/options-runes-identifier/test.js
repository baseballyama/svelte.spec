import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.boolean"],
	description: "An identifier is not a static value, even in shorthand form",
	kind: 'compile-error',
	error: { code: "svelte_options_invalid_attribute_value" }
});
