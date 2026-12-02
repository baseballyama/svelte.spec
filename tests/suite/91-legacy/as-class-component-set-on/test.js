import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.as-class-component', 'legacy.api.v4.set', 'legacy.api.v4.on'],
	description: 'The constructor returned by asClassComponent gives instances whose $set changes only the given props at the next flush and whose $on listeners are called in registration order',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['1 0', '1 2', ['first', 3], ['second', 3]]);
	}
});
