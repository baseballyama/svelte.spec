import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.class-expression', 'store.sub.module-file'],
	description: 'In a module, a class expression named $C where C is a top-level declaration is rejected with the code a $C reference would get',
	kind: 'compile-error',
	error: { code: 'store_invalid_subscription_module' }
});
