import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.syntax-error.expected-token","notation.grammar.whole-input"],
	description: "An expression tag without its closing } is rejected with expected_token",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "expected_token" }
});
