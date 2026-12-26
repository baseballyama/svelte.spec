import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.update.deep'],
	description:
		'An exception thrown while a nested object is read deeply is ignored: the properties after it are still dependencies',
	kind: 'runtime',

	test({ assert, target, flushSync, logs }) {
		assert.deepEqual(logs, []);
		const [k, x] = target.querySelectorAll('button');
		k.click();
		flushSync();
		assert.deepEqual(logs, ['update']);
		x.click();
		flushSync();
		assert.deepEqual(logs, ['update', 'update']);
	}
});
