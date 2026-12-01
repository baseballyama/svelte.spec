import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.reserved","notation.identifier.error-reserved"],
	description: "The template reserved word `implements` is not accepted as the index of an each block",
	kind: 'compile-error',
	error: { code: "unexpected_reserved_word" }
});
