import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.precedence', 'event.svelte-element'],
	description:
		'For types run by a managed listener (the non-delegated type ping, and click with the capture suffix), only the last of a same-named event attribute and spread property is called, on an element with a spread and on a svelte:element. Client and hydrate only: events are dispatched.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		for (const p of target.querySelectorAll('p')) {
			p.dispatchEvent(new window.Event('ping'));
		}
		const [a, b] = target.querySelectorAll('p');
		a.click();
		b.click();
		assert.deepEqual(logs, [
			['a', 'spread'],
			['b', 'attribute'],
			['c', 'spread'],
			['d', 'attribute'],
			['a', 'spread capture'],
			['b', 'attribute capture']
		]);
	}
});
