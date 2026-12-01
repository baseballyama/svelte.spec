import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.syntax"],
	description: "All forms of the each block are accepted",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
