import { defineTest } from '#harness';

export default defineTest({
	spec: ["key.opening-whitespace"],
	description: "In legacy mode, white space between { and #key is allowed",
	kind: 'compile',
	compileOptions: {"runes":false},
	warnings: []
});
