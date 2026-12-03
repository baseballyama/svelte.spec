import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.dynamic', 'reactivity.inv.no-spurious-reruns'],
	description: 'The dependencies of a reaction are the signals read by its most recent run',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [toggle, a, b] = target.querySelectorAll('button');
		b.click();
		flushSync();
		assert.deepEqual(logs, ['a 0']);
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['a 0', 'b 1']);
		a.click();
		flushSync();
		assert.deepEqual(logs, ['a 0', 'b 1']);
		b.click();
		flushSync();
		assert.deepEqual(logs, ['a 0', 'b 1', 'b 2']);
	}
});
