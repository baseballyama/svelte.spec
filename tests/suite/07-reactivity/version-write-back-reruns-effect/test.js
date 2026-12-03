import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.version.new-on-change', 'reactivity.inv.no-spurious-reruns'],
	description: 'Each change creates a new version; writing a different value and then the original value again in one batch still re-runs dependent effects',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0', 'effect 0']);
	}
});
