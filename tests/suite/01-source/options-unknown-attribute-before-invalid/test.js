import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.unknown-attribute"],
	description: "Attributes are checked in source order",
	kind: 'compile-error',
	error: { code: "svelte_options_unknown_attribute" }
});
