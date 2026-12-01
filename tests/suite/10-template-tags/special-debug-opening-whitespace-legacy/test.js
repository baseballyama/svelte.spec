import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.opening-whitespace"],
	description: "White space between { and @ of a debug tag is allowed in legacy mode",
	kind: "compile",
	compileOptions: {"runes":false},
	warnings: []
});
