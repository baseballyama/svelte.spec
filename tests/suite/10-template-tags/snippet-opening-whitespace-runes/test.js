import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.opening-whitespace"],
	description: "White space between { and # of a snippet block is rejected in runes mode",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"block_unexpected_character"}
});
