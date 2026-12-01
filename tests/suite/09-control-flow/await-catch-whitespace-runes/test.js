import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.opening-whitespace"],
	description: "In runes mode, white space between { and :catch with an error pattern is rejected with block_unexpected_character",
	kind: 'compile-error',
	compileOptions: {"runes":true},
	error: { code: 'block_unexpected_character' }
});
