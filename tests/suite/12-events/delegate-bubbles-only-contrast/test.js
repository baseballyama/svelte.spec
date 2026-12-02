import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.bubbles-only', 'event.attach.direct'],
	description: 'A non-bubbling event of a delegated type (input) dispatched on an element does not run its delegated handler, while a non-bubbling event of a non-delegated type reaches the managed listener on the element; the same delegated type with bubbles: true runs the handlers',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		const input = target.querySelector('input');
		input.dispatchEvent(new window.Event('input'));
		input.dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, ['input ping']);
		input.dispatchEvent(new window.Event('input', { bubbles: true }));
		assert.deepEqual(logs, ['input ping', 'input delegated', 'div input']);
	}
});
