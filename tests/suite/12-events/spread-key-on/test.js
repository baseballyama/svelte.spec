import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.handler', 'event.svelte-element', 'event.attr.empty-type'],
	description: 'A spread property named exactly on, and the attribute on of a svelte:element, is a handler for the event type that is the empty String and is not set as an attribute',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div id="a"></div><div id="b"></div>',
	test({ target, assert, logs, window }) {
		const [a, b] = target.querySelectorAll('div');
		a.dispatchEvent(new window.Event(''));
		b.dispatchEvent(new window.Event(''));
		assert.deepEqual(logs, ['spread empty', 'svelte:element empty']);
	}
});
