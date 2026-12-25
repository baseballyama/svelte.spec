import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.teardown.values', 'reactivity.inv.teardown-view'],
	description: 'While the user effects of a flush run, a teardown sees a source that an earlier user effect wrote with the value it had when the user effects started, and the other sources written by the event with their values from before the event (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(logs[0], 'teardown 1 0');
	}
});
