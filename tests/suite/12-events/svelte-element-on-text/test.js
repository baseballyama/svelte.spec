import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.svelte-element', 'event.attr.empty-type', 'event.spread.not-callable'],
	description:
		'On the client, an attribute named exactly on of a svelte:element, written as text or as a String expression, is a spread event handler for the empty event type: it is not set as an attribute, and dispatching an event of type "" throws a TypeError from the listener. Client only: server rendering serializes the text attribute, which is implementation-defined (Annex E), so the hydrated element may keep it.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	html: '<div id="a"></div><div id="b"></div>',
	runtimeError: 'event_test_type_error',
	test({ target, assert, window }) {
		const reported = [];
		const tag = (e) => {
			reported.push(e.error?.constructor?.name);
			if (e.error instanceof TypeError) e.error.code = 'event_test_type_error';
		};
		window.addEventListener('error', tag);
		try {
			for (const div of target.querySelectorAll('div')) {
				assert.equal(div.hasAttribute('on'), false);
				div.dispatchEvent(new window.Event(''));
			}
		} finally {
			window.removeEventListener('error', tag);
		}
		assert.deepEqual(reported, ['TypeError', 'TypeError']);
	}
});
