import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.runes-declarations'],
	description: 'A variable whose name starts with $ in a function inside a then pattern',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'dollar_prefix_invalid' }
});
