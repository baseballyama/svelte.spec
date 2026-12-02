import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.thenable'],
	description: 'An exception thrown while reading the then property of the value propagates to the enclosing error boundary (client and hydrate only: the value becomes such an object after an update)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>bad</button><output><b>1</b></output>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>bad</button><p>then getter</p>');
	}
});
