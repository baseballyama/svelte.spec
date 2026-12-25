import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.root.independent', 'reactivity.effect.root-independent', 'reactivity.inv.no-lost-updates'],
	description: 'An effect root created while a template expression is evaluated keeps running when both depend on the same state',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target, flushSync, logs }) {
		const button = target.querySelector('button');
		assert.deepEqual(logs, ['root 0']);

		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.equal(button.textContent, '2');
		assert.deepEqual(logs, ['root 0', 'root 1', 'root 2']);
	}
});
