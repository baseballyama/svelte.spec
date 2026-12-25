import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.eager.no-pending', 'sec-evaluateeager', 'if.select'],
	description: 'A write that removes the branch containing $state.eager(e) does not evaluate the deriveds that e reads with the new state: the check of the eager dependencies waits for a microtask, and by then the branch is gone (client and hydrate: the server does not update)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ assert, target, flushSync, tick }) {
		target.querySelector('button').click();
		flushSync();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>clear</button><p>none</p>');
	}
});
