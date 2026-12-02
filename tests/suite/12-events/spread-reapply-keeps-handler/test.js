import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.update', 'event.spread.handler'],
	description: 'When the merged object is computed again because the spread changes, event attributes written on the element keep working, once per event (ported from runtime-runes/event-spread-rerun). Client only: the spread changes during the first render.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	test({ target, assert, logs, flushSync, window }) {
		flushSync();
		const input = target.querySelector('input');
		assert.equal(input.getAttribute('title'), 't');
		input.dispatchEvent(new window.Event('input', { bubbles: true }));
		input.dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, ['input', 'ping']);
	}
});
