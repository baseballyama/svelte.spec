import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.unknown-attribute"],
	description: "An unknown attribute on <svelte:options>",
	kind: 'compile-error',
	error: { code: "svelte_options_unknown_attribute" }
});
