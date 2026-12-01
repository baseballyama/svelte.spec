import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.key-without-as"],
	description: "A key that is an expression involving the index still makes the block keyed",
	kind: 'compile-error',
	error: { code: 'each_key_without_as' }
});
