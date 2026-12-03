import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.raw.setup'],
	description: 'An effect that setup creates while the component is first rendered belongs to the rendered snippet: once the snippet is destroyed, a change of the argument does not run it again. In hydrate mode setup is called with the adopted element; server mode checks only the HTML, because setup is not called on the server',
	kind: 'runtime',
	html: '<button>inc</button><button>hide</button><b>x</b>',

	test({ target, assert, flushSync, logs }) {
		const [inc, hide] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		hide.click();
		flushSync();
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['effect 1', 'effect 2']);
	}
});
