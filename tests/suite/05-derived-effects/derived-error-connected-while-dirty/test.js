import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.error', 'reactivity.inv.no-lost-updates'],
	description: 'A derived that was evaluated before without a reaction, and that throws when an effect reads it for the first time, is subscribed to its dependencies: the effect runs again on every change of them (expected failure). Client and hydrate only: the server runs no effects',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		for (const button of target.querySelectorAll('button')) {
			button.click();
			flushSync();
		}
		assert.deepEqual(logs, ['effect error 2', 'effect 0', 'effect 5']);
	}
});
