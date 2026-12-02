import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.change'],
	description: 'An exception thrown while evaluating the key expression propagates to the enclosing error boundary (client and hydrate only: the exception occurs after an update; the server does not evaluate the key)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>next</button><output><span>0</span></output>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>next</button><p>bad key</p>');
	}
});
