import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.opening-whitespace"],
	description: "The rule applies regardless of the amount of white space (reference bug: only detected within 10 code units)",
	kind: 'compile-error',
	compileOptions: {"runes":true},
	error: { code: 'block_unexpected_character' }
});
