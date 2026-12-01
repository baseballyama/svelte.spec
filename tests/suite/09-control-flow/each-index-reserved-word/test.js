import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.index-identifier"],
	description: "The index must not be a reserved word: unexpected_reserved_word",
	kind: 'compile-error',
	error: { code: 'unexpected_reserved_word' }
});
