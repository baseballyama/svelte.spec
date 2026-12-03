import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.applies', 'batch.flushsync.nested', 'ce.compile.accessor-sync'],
	description: 'A template effect that sets a prop of a host calls flushSync() inside the flush (through the accessor of the hosted instance); the outer flushSync() still applies the other parts of the same update, such as an each block (no server mode: hosted instances exist only on the client). Fails against the reference: each explicit flushSync() leaves the each block at the old value while the host is updated, and a later microtask flush (for example after another click) brings it up to date, so the update is delayed, not lost for good. The cause was traced by instrumenting the traversal: the accessor flushes inside the traversal, the each block then writes its item source, which creates a batch, and the end of the traversal drops it (the dropped-batch defect of Annex F)',
	kind: 'runtime',
	// the reference keeps a batch of this test that no public API completes; run it in a worker of its own
	isolate: true,
	modes: ['client'],

	async test({ assert, target, tick, flushSync }) {
		await tick();
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('span').textContent, '2');
		await tick();
		assert.equal(target.querySelector('span').textContent, '2');
	}
});
