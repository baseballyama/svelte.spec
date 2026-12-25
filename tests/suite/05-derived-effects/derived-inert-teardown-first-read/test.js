import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.inert.unevaluated'],
	description: 'A read by a teardown function of a derived that was never evaluated stores nothing: the first read after the destruction evaluates the derived again, and later reads return that value (client only: effect roots do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ module, assert }) {
		assert.deepEqual(module.run(), ['evaluate 1', 'teardown 1', 'evaluate 2', 2, 2]);
	}
});
