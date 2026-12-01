import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.opening-whitespace"],
	description: "White space between { and :else of an each block is allowed",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
