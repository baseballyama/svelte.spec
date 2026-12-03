import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.syntax'],
	description: 'A type annotation in a declaration tag without lang="ts" is rejected with js_parse_error (ported from compiler-errors/ts-annotation-no-lang-declaration)',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
