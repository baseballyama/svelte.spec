import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.binding', 'scope.dollar.depth'],
	description: 'A module-script variable named $ is rejected',
	kind: 'compile-error',
	error: { code: 'dollar_binding_invalid' }
});
