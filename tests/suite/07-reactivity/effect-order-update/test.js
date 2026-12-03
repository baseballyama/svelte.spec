import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.order-update', 'reactivity.effect.pre-sees-old-dom', 'reactivity.effect.teardown-before-rerun', 'reactivity.inv.effect-order'],
	description: 'In a flush, pre effects and template effects run in tree order before any $effect; then $effects run in tree order; each re-run is preceded by its teardown',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [
			'parent pre teardown',
			'parent pre 1 dom=0',
			'child pre teardown',
			'child pre 1',
			'child effect teardown',
			'child effect 1',
			'child effect2 teardown',
			'child effect2 1',
			'parent effect teardown',
			'parent effect 1 dom=1'
		]);
	}
});
