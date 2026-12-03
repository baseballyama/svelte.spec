import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override.const-binding'],
	description: 'A bind: directive whose expression is a derived variable bound by the destructuring pattern of a const declaration is rejected with constant_binding',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
