import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.opening-whitespace"],
	description: "White space between { and # of a snippet block is allowed in legacy mode",
	kind: "compile",
	compileOptions: {"runes":false},
	warnings: []
});
