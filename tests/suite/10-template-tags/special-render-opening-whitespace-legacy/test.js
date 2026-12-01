import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.opening-whitespace"],
	description: "White space between { and @ of a render tag is rejected even in legacy mode",
	kind: "compile-error",
	compileOptions: {"runes":false},
	error: {"code":"block_unexpected_character"}
});
