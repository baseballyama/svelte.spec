import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.accessors-runes"],
	description: "accessors={false} in <svelte:options> also warns in runes mode",
	kind: 'compile-warning',
	warnings: ["options_deprecated_accessors"]
});
