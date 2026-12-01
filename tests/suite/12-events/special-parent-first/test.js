import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.special.parent-first'],
	description: 'For one object and phase, the handlers of svelte:window, svelte:document and svelte:body of a component run before those of the components it renders, even when a child component comes before the special element in source order; sibling children run in source order. Client and hydrate only: the test dispatches events.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ assert, logs, document, window }) {
		document.body.dispatchEvent(new window.Event('ping', { bubbles: true }));
		assert.deepEqual(logs, [
			'body parent',
			'body child 1',
			'body child 2',
			'document parent',
			'document child 1',
			'document child 2',
			'window parent',
			'window child 1',
			'window child 2'
		]);
	}
});
