import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.opening-whitespace"],
	description: "White space between { and @ of a const tag is rejected in runes mode",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"block_unexpected_character"}
});
