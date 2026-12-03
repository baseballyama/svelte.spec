import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.microtask', 'batch.flushsync.callback'],
	description: 'A write made after flushSync(fn) has returned starts a new batch, which is flushed by a microtask (ported from the svelte sample flush-sync-no-scheduled)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert }) {
		const main = target.querySelector('main');
		assert.htmlEqual(main.innerHTML, '<div>true</div>');
		target.querySelector('button').click();
		await Promise.resolve();
		assert.htmlEqual(main.innerHTML, '<div>false</div><div>false</div>');
	}
});
