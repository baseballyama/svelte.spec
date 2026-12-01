import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.opening-whitespace"],
	description: "White space between { and #each is rejected with block_unexpected_character in runes mode",
	kind: 'compile-error',
	compileOptions: {"runes":true},
	error: { code: 'block_unexpected_character' }
});
