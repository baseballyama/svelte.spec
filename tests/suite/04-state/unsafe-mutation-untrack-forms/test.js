import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.unsafe-mutation.untrack', 'state.unsafe-mutation.proxy', 'state.unsafe-mutation.template'],
	description: 'Inside untrack, deleting a property of a state proxy in a derived, and assigning state in the condition of an if block or in a function called by an expression tag, does not throw (client only: the server does not track reactions)',
	kind: 'runtime',
	modes: ['client'],
	html: '<button>inc</button><p>0 text</p><button>log</button>',

	test({ target, assert, flushSync, logs }) {
		const [inc, log] = target.querySelectorAll('button');
		log.click();
		assert.deepEqual(logs, [[1, false, 0]]);
		inc.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>1 text</p>');
	}
});
