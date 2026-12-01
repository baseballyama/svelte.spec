import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.runes-false"],
	description: "With runes: false, a subscription to an undeclared lowercase name subscribes to a global",
	kind: 'runtime',
	compileOptions: {runes: false},
	html: "<p>lower</p>"
});
