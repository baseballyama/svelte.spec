import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-spurious-reruns', 'reactivity.derived.disconnect-owned-effects'],
	description: 'When a derived is connected again, its suspended owned effect runs again although no signal it read has changed; its owned effect without a teardown, which was not suspended, does not run again',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [toggle] = target.querySelectorAll('button');
		assert.deepEqual(logs.splice(0), ['with teardown 0', 'without teardown 0']);
		toggle.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['teardown']);
		toggle.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['with teardown 0']);
	}
});
