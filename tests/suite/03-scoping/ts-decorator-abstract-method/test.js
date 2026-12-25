import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.invalid.decorator'],
	description: 'A decorator on an abstract method is rejected like a decorator on any other class member, although the method itself is erased',
	kind: 'compile-error',
	error: { code: 'typescript_invalid_feature' }
});
