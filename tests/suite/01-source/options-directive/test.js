import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.attribute-kind"],
	description: "A directive on <svelte:options>",
	kind: 'compile-error',
	error: { code: "svelte_options_invalid_attribute" }
});
