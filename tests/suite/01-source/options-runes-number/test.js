import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.boolean"],
	description: "runes={1} is a number literal, not a Boolean",
	kind: 'compile-error',
	error: { code: "svelte_options_invalid_attribute_value" }
});
