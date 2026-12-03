import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.move', 'ce.lifecycle.destroy', 'ce.data.svelte-element'],
	description: 'Hosts rendered by a keyed each block keep their instances (and internal state) when the block moves them, and destroy them when their item is removed (no server mode: hosted instances exist only on the client)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ assert, target, logs, flushSync }) {
		await Promise.resolve();
		flushSync();
		const hosts = () => [...target.querySelectorAll('ce-t-template-each-item')];
		const text = () => hosts().map((h) => h.shadowRoot.textContent.trim());
		assert.deepEqual(text(), ['a 0', 'b 0', 'c 0']);
		assert.deepEqual(logs.splice(0), ['create a', 'create b', 'create c']);
		hosts()[0].shadowRoot.querySelector('button').click();
		flushSync();
		assert.deepEqual(text(), ['a 1', 'b 0', 'c 0']);
		target.querySelector('.reverse').click();
		flushSync();
		await Promise.resolve();
		flushSync();
		assert.deepEqual(text(), ['c 0', 'b 0', 'a 1']);
		assert.deepEqual(logs.splice(0), []);
		target.querySelector('.drop').click();
		flushSync();
		await Promise.resolve();
		flushSync();
		assert.deepEqual(text(), ['b 0', 'a 1']);
		assert.deepEqual(logs.splice(0), ['destroy c']);
	}
});
