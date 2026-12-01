import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.derived-import","store.sub.rune-conflict"],
	description: "$derived is a store subscription when derived is imported from another module",
	kind: 'compile-warning',
	warnings: ["store_rune_conflict"]
});
