import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.opening-whitespace"],
	description: "White space between { and #each is rejected with block_unexpected_character in legacy mode too",
	kind: 'compile-error',
	compileOptions: {"runes":false},
	error: { code: 'block_unexpected_character' }
});
