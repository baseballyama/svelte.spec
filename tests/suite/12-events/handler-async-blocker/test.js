import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.reevaluated'],
	description:
		'With experimental.async, handler identifiers declared after a top-level await of the instance script are read when the event is dispatched (delegated, non-delegated and svelte:window handlers)',
	kind: 'runtime',
	compileOptions: { runes: true, experimental: { async: true } },
	modes: ['client', 'hydrate'],
	async test({ target, assert, logs, tick, window }) {
		await new Promise((r) => setTimeout(r));
		await tick();

		target.querySelector('button')?.click();
		target.querySelector('div')?.dispatchEvent(new window.MouseEvent('mouseenter'));
		window.dispatchEvent(new window.Event('resize'));

		assert.deepEqual(logs, ['click', 'mouseenter', 'resize']);
	}
});
