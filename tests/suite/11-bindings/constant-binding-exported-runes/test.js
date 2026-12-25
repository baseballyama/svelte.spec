import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment', 'scope.assign.binding-const'],
	description: 'In runes mode, bind: to an exported const is rejected with constant_binding',
	kind: 'compile-error',
	error: { code: 'constant_binding' },
	compileOptions: { runes: true }
});
