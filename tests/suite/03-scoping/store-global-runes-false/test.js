import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.runes-false","store.sub.global"],
	description: "Near miss: with runes: false a subscription to an undeclared name is allowed",
	kind: 'compile',
	compileOptions: {runes: false},
	warnings: []
});
