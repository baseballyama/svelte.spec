import { defineTest } from '#harness';

export default defineTest({
	spec: ["key.opening-whitespace"],
	description: "In runes mode, white space between { and #key is rejected with block_unexpected_character",
	kind: 'compile-error',
	compileOptions: {"runes":true},
	error: { code: 'block_unexpected_character' }
});
