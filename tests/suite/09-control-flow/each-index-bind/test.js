import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.index-binding', 'scope.assign.binding-const'],
	description: 'A bind: directive whose target is the index is rejected with constant_binding',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
