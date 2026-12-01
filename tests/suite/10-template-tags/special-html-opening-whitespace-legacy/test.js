import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.opening-whitespace"],
	description: "White space between { and @ of an HTML tag is allowed in legacy mode",
	kind: "compile",
	compileOptions: {"runes":false},
	warnings: []
});
