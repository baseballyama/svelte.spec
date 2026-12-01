import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.rune-conflict","store.sub.rune-name-declared"],
	description: "Calling $state when a top-level state exists warns",
	kind: 'compile-warning',
	warnings: ["store_rune_conflict"]
});
