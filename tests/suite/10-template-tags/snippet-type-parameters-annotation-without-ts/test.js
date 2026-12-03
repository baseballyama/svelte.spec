import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.type-parameters","notation.syntax-error.ts-retry"],
	description: "Without lang=\"ts\", type parameters together with a parameter type annotation are rejected with js_parse_error, because the component parses with TypeScript syntax (ported from compiler-errors/ts-annotation-no-lang-generic-snippet)",
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
