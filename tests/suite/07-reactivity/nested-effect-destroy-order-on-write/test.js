import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.children-destroyed-first', 'reactivity.effect.teardown-previous-values', 'reactivity.inv.teardown-once', 'reactivity.inv.update-order'],
	description: 'When a write makes a parent effect re-run and removes the condition of its child, the child is destroyed (its teardown first) without running again, then the parent teardown runs; both see the values from before the batch (ported from the svelte sample nested-effect-conflict)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, flushSync, logs }) {
		flushSync(() => target.querySelector('button').click());
		await Promise.resolve();
		assert.deepEqual(logs, ['top level', 'inner 0', 'destroy inner 0', 'destroy outer 0']);
	}
});
