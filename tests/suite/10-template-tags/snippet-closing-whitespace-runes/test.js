import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.opening-whitespace"],
	description: "White space between { and / of the closing tag is allowed in runes mode",
	kind: "compile",
	compileOptions: {"runes":true},
	warnings: []
});
