import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.syntax'],
	description: 'White space is allowed around the = of an on: directive',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['ws']);
	}
});
