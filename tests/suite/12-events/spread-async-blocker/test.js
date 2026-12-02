import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.handler', 'event.svelte-element'],
	description: 'With experimental.async, spread event handlers and svelte:element event attributes whose values are declared after a top-level await are attached once the await has resolved',
	kind: 'runtime',
	compileOptions: { runes: true, experimental: { async: true } },
	modes: ['client', 'hydrate'],
	async test({ target, assert, logs, tick, window }) {
		await new Promise((r) => setTimeout(r));
		await tick();
		target.querySelector('button').click();
		target.querySelector('button').dispatchEvent(new window.Event('ping'));
		target.querySelector('p').dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, ['click', 'ping', 'ping']);
	}
});
