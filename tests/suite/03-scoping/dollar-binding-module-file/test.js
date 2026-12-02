import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.binding', 'scope.dollar.runes-declarations'],
	description: 'In a module, a variable named $ is rejected at any depth',
	kind: 'compile-error',
	error: { code: 'dollar_binding_invalid' }
});
