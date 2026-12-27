import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.set-untracked'],
	description:
		'The setter of bind:volume is called outside of any reaction when an effect dispatches the volumechange event, and the signals that it reads are not dependencies of the effect (client and hydrate: events and effects are client behaviors)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['effect', [false, 0]]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['effect', [false, 0]]);
	}
});
