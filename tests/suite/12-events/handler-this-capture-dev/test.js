import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.this-and-arguments', 'event.delegate.this', 'event.spread.this-and-arguments'],
	description: 'Dev mode: handlers of delegated, non-delegated and capture-suffixed attributes, and of svelte:element, are called with their element as this and the event as the only argument',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	test({ target, assert, logs, window }) {
		target.querySelector('button').click();
		target.querySelector('p').dispatchEvent(new window.Event('ping'));
		target.querySelector('section').dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, [
			['capture', 'DIV', 1, 'click'],
			['delegated', 'BUTTON', 1, 'click'],
			['direct', 'P', 1, 'ping'],
			['svelte:element', 'SECTION', 1, 'ping']
		]);
	}
});
