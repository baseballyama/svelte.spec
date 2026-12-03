import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.root-independent', 'reactivity.inv.teardown-once'],
	description: 'An $effect.root created inside an effect or a derived is not destroyed when its creator re-runs, re-evaluates or is destroyed (the teardowns of its effects never run here, not even on unmount)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [n, x] = target.querySelectorAll('button');
		logs.length = 0;
		n.click();
		flushSync();
		x.click();
		flushSync();
		assert.deepEqual(logs, ['C teardown 0', 'root child 1', 'derived root child 1']);
	}
});
