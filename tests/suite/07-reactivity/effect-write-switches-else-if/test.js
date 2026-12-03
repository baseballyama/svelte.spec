import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.eager-block', 'reactivity.inv.update-order'],
	description: 'A user effect that alternately selects the two branches of an {#if}/{:else if} chain renders exactly the selected branch each time, and never the {:else} branch (ported from the svelte sample guard-else-effect)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		logs.length = 0;
		for (let i = 0; i < 4; i++) {
			button.click();
			flushSync();
		}
		assert.deepEqual(logs, ['one', 'two', 'one', 'two']);
	}
});
