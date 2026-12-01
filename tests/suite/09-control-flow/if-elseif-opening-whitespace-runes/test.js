import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.opening-whitespace"],
	description: "In runes mode, white space between { and :else if is rejected with block_unexpected_character",
	kind: 'compile-error',
	compileOptions: {"runes":true},
	error: { code: 'block_unexpected_character' }
});
