import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.reserved","notation.identifier.error-reserved"],
	description: "A template reserved word is not accepted as a shorthand attribute name",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "unexpected_reserved_word" }
});
