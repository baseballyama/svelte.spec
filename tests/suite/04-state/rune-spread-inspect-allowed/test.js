import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.spread"],
	description: "$inspect is the only rune that accepts a spread argument",
	kind: 'compile',
	warnings: []
});
