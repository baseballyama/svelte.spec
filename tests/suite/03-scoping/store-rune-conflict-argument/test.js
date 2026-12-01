import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.rune-conflict"],
	description: "The warning is also emitted when the reference is an argument of a call",
	kind: 'compile-warning',
	warnings: ["store_rune_conflict"]
});
