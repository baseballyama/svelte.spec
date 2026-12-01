import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.global"],
	description: "Near miss: a subscription to an undeclared name that does not start with a lowercase letter is allowed",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
