import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.opening-whitespace"],
	description: "In legacy mode, white space between { and #if is allowed",
	kind: 'compile',
	compileOptions: {"runes":false},
	warnings: []
});
