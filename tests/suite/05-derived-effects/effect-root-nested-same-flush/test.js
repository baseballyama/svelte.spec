import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.root.independent', 'reactivity.effect.root-independent', 'reactivity.inv.no-lost-updates'],
	description: 'An effect root created by an effect keeps running when the effect re-runs in the same flush in which a dependency of the root changes',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target, flushSync, logs }) {
		const [both, b] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['b 0']);

		both.click();
		flushSync();
		b.click();
		flushSync();
		assert.deepEqual(logs, ['b 0', 'b 1', 'b 2']);
	}
});
