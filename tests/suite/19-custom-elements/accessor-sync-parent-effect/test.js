import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.accessor-sync', 'ce.prop.set-sync'],
	description: 'A parent $effect assigns a declared prop of a connected host and reads the shadow root on the next line: the content is already updated, because the assignment itself flushes, both when the effect runs inside flushSync() and when it runs in a microtask flush (client only: hosted instances exist only on the client; the host is not rendered with attributes, so hydrate adds nothing)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [start, inc] = target.querySelectorAll('button');
		start.click();
		flushSync();
		assert.deepEqual(logs, ['1 1']);
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['1 1', '2 2']);
		inc.click();
		await tick();
		assert.deepEqual(logs, ['1 1', '2 2', '3 3']);
	}
});
