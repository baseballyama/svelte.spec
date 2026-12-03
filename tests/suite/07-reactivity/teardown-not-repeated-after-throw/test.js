import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-cleared', 'reactivity.inv.teardown-once', 'sec-runteardown'],
	description: 'When the run after a teardown throws (no boundary), the effect has no teardown: the teardown of the earlier run is not called again before the next run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['run 0']);
		button.click();
		assert.throws(() => flushSync(), /boom/);
		assert.deepEqual(logs, ['run 0', 'teardown of run 0', 'run 1']);
		button.click();
		flushSync();
		assert.deepEqual(logs, ['run 0', 'teardown of run 0', 'run 1', 'run 2']);
	}
});
