import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.hydrate', 'snippet.params.reactive'],
	description: 'Snippet blocks inside an element do not disturb the hydration of the following nodes, and a rendered snippet stays reactive after hydration (ported from hydration/no-reset-snippet)',
	kind: 'runtime',
	html: '<div><b>1</b><span>something</span><button>inc</button></div>',

	test({ target, assert, flushSync }) {
		const b = target.querySelector('b');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><b>2</b><span>something</span><button>inc</button></div>');
		assert.equal(target.querySelector('b'), b);
	}
});
