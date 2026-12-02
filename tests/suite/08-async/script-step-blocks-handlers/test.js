import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.suspend'],
	description: 'Event handlers declared after a top-level await, on elements and on svelte:window, are attached once the script step has run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs, window }) {
		await new Promise((r) => setTimeout(r, 5));
		await tick();
		target.querySelector('button')?.click();
		target.querySelector('div')?.dispatchEvent(new window.MouseEvent('mouseenter'));
		window.dispatchEvent(new window.Event('resize'));
		assert.deepEqual(logs, ['click', 'mouseenter', 'resize']);
	}
});
