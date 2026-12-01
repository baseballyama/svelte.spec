import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.handler-dynamic'],
	description: 'When the handler expression of an on: directive changes, later events call the new handler',
	kind: 'runtime',
	test({ target, assert, logs, flushSync }) {
		const [x, swap] = target.querySelectorAll('button');
		x.click();
		swap.click();
		flushSync();
		x.click();
		assert.deepEqual(logs, ['a', 'b']);
	}
});
