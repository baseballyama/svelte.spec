import { defineTest } from '#harness';

export default defineTest({
	spec: ["key.syntax"],
	description: "Forms of the key block with optional white space are accepted",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
