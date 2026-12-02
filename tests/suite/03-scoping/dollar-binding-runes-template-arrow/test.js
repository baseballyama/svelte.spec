import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.binding', 'scope.dollar.runes-declarations'],
	description: 'In runes mode, a variable named $ inside a template function is rejected',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'dollar_binding_invalid' }
});
