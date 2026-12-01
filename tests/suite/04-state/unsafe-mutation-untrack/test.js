import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.untrack"],
	description: "Writing a state variable or a state proxy property inside untrack while a derived is evaluated does not throw (client only: the server does not track reactions)",
	kind: 'runtime',
	modes: ['client'],
	html: '<button>inc</button><p>0 1 0</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>2 2 1</p>');
	}
});
