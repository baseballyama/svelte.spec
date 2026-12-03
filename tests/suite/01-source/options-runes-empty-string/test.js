import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.boolean"],
	description: "runes=\"\" is the empty string, not a Boolean",
	kind: 'compile-error',
	error: { code: "svelte_options_invalid_attribute_value" }
});
