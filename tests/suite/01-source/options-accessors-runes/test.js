import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.accessors-runes"],
	description: "accessors in <svelte:options> is deprecated in runes mode",
	kind: 'compile-warning',
	warnings: ["options_deprecated_accessors"]
});
