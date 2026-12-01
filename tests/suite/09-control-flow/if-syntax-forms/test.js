import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.syntax"],
	description: "All forms of the if block, with optional white space where the grammar allows it, are accepted",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
