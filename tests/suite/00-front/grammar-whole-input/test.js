import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.grammar.whole-input","conformance.compiler.reject"],
	description: "A valid prefix followed by text that cannot be matched is rejected",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "block_unexpected_close" }
});
