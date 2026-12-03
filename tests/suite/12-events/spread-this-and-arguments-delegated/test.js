import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.this-and-arguments', 'event.delegate.this', 'event.spread.delegated'],
	description:
		'A delegated spread event handler (click, input on an element with a spread, click on a svelte:element) is called with the element as the this value and the event as its only argument. Client and hydrate only: events are dispatched.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		target.querySelector('button').click();
		target.querySelector('span').click();
		target.querySelector('input').dispatchEvent(new window.Event('input', { bubbles: true }));
		assert.deepEqual(logs, [
			['BUTTON', 1, 'click'],
			['SPAN', 1, 'click'],
			['INPUT', 1, 'input']
		]);
	}
});
