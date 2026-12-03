import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.nested', 'reactivity.effect.eager-block'],
	description: 'flushSync() called by a user effect after it selected a new {#if} branch renders that branch before it returns (ported from the svelte sample effect-flush-sync-if)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		flushSync(() => target.querySelector('button').click());
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>shown</p>');
		assert.deepEqual(logs, ['after flush shown']);
	}
});
