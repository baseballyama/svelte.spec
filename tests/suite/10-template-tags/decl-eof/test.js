import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.syntax"],
	description: "A declaration tag that ends with the source text is rejected with unexpected_eof (ported from compiler-errors/declaration-tag-trailing-slash)",
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
