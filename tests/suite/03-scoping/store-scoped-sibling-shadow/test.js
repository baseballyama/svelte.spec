import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.scoped","store.sub.declared-store"],
	description: "Near miss: a shadowing parameter elsewhere does not affect a reference where the store is not shadowed",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
