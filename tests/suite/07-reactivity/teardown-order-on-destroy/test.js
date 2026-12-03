import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-on-destroy', 'reactivity.inv.teardown-once'],
	description: 'Destroying an effect subtree runs the teardowns of its effects, siblings in creation order',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelectorAll('button')[1].click();
		flushSync();
		assert.deepEqual(logs, ['child pre teardown', 'child effect teardown', 'child effect2 teardown']);
	}
});
