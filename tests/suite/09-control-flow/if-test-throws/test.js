import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select'],
	description: 'An exception thrown while evaluating a test propagates out of the if block to the enclosing error boundary (only client and hydrate modes: the exception occurs after an update)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>next</button><output>no</output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>next</button><p>bad test</p>');
	}
});
