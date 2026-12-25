import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.read.current'],
	description: 'When a dependency that has an owner throws while a derived is checked for changes, the read of the derived throws the exception even if its function would catch it; the next read evaluates the function (client only: effect roots do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ module, assert }) {
		assert.deepEqual(module.run(), [0, 'thrown boom', 'caught boom']);
	}
});
