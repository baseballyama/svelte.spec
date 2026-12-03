import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.svelte-element', 'batch.flushsync.applies'],
	description: 'When flushSync() applies a parent update that sets a declared prop of a host, the property assignment reaches the hosted instance and the host is updated when flushSync() returns (no server mode: hosted instances exist only on the client). This does not show that the accessor flushes by itself (ce.compile.accessor-sync): the outer flushSync() would apply the update anyway. The rest of the parent update is tested by parent-flush-each-after-host-accessor',
	kind: 'runtime',
	// the reference keeps a batch of this test that no public API completes; run it in a worker of its own
	isolate: true,
	modes: ['client', 'hydrate'],

	async test({ assert, target, tick, flushSync }) {
		await tick();
		const el = target.querySelector('ce-t-set-during-flush');
		assert.equal(el.shadowRoot.textContent.trim(), '1');
		target.querySelector('button').click();
		flushSync();
		assert.equal(el.shadowRoot.textContent.trim(), '2');
		assert.equal(el.value, 2);
	}
});
