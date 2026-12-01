import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.derived-owned'],
	description: 'The signal of an effect owned by a derived is not aborted when the derived re-evaluates; when the derived disconnects, the teardown runs and then the signal is aborted',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [inc, hide] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['effect 0']);
		logs.length = 0;
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['teardown 0 aborted=false', 'effect 1']);
		logs.length = 0;
		hide.click();
		flushSync();
		assert.deepEqual(logs, ['teardown 1 aborted=false', 'aborted 1']);
	}
});
