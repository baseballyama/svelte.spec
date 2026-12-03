import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.set-untracked'],
	description: 'Signals read by a setter that a binding calls while an $effect is running (the effect dispatches the input event) are not dependencies of that effect: changing them does not run the effect again (client and hydrate: events and effects are client behaviors)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'typed 0');
		assert.deepEqual(logs, ['effect', 'set typed 0']);

		button.click();
		flushSync();
		assert.equal(output.textContent, 'typed 1');
		assert.deepEqual(logs, ['effect', 'set typed 0']);
	}
});
