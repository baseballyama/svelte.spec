import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-cleared', 'reactivity.inv.teardown-once', 'sec-runteardown'],
	description: 'When the run after a teardown throws and the error boundary destroys the effect, the teardown of the earlier run is not called again by the destruction',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['run 0']);
		button.click();
		flushSync();
		assert.deepEqual(logs, ['run 0', 'teardown of run 0', 'run 1', 'handled boom']);
	}
});
