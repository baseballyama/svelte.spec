import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.syntax.type-parameters', 'notation.syntax-error.ts-retry'],
	description: 'Without lang="ts", type parameters of a snippet without parameter annotations are rejected with js_parse_error when the component matches again with TypeScript syntax and contains TypeScript syntax later in the template ({x as any}); compare snippet-type-parameters-without-ts (expected_token)',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
