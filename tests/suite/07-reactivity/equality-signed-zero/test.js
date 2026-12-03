import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.signed-zero', 'reactivity.source.read-after-write'],
	description: 'Equality is ===, so writing -0 over +0 is not a change and the source keeps +0, also for a read right after the write',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['plus zero', 'read plus zero']);
	}
});
