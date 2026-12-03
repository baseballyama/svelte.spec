import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.immutable-runes"],
	description: "immutable={false} in runes mode is also deprecated",
	kind: 'compile-warning',
	warnings: ["options_deprecated_immutable"]
});
