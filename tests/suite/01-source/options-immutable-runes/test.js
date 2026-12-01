import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.immutable-runes"],
	description: "immutable in <svelte:options> is deprecated in runes mode",
	kind: 'compile-warning',
	warnings: ["options_deprecated_immutable"]
});
