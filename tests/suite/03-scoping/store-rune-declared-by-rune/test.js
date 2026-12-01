import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.rune-declared-by-rune"],
	description: "Bindings named after runes that are created by runes do not turn the runes into store subscriptions",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
