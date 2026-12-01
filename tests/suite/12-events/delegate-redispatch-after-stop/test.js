import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.redispatch'],
	description:
		'A delegated handler stops the first dispatch of an Event object. Whether the delegated handlers run when the same object is dispatched a second time is implementation-defined, but that dispatch reaches the document, so they MUST run at the third dispatch',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		const event = new window.MouseEvent('click', { bubbles: true });
		const button = target.querySelector('button');
		button.dispatchEvent(event);
		assert.deepEqual(logs, ['button']);
		// second dispatch: implementation-defined (the reference runs no delegated handler)
		button.dispatchEvent(event);
		logs.length = 0;
		button.dispatchEvent(event);
		assert.deepEqual(logs, ['button', 'outer']);
	}
});
