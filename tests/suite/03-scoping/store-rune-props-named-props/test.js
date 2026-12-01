import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.rune-declared-by-rune"],
	description: "A prop named props does not turn $props into a store subscription",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
