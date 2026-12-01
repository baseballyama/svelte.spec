import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.as-class-component', 'legacy.api.v4.on'],
	description: 'asClassComponent returns a constructor; $on listeners are called with the instance as this and can be removed with the returned function',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, logs }) {
		assert.deepEqual(logs, [['x', 5, true]]);
	}
});
