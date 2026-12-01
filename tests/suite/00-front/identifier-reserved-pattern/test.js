import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.reserved","notation.identifier.error-reserved","notation.external.pattern.identifier"],
	description: "A template reserved word is not accepted as an identifier pattern",
	kind: 'compile-error',
	error: { code: "unexpected_reserved_word" }
});
