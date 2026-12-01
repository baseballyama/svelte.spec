import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.rune-conflict","store.sub.rune-name-declared"],
	description: "A prop named state makes $state() a store subscription call",
	kind: 'compile-warning',
	warnings: ["store_rune_conflict"]
});
