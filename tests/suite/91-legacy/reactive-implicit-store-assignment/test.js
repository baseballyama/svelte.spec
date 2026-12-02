import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration'],
	description: 'An identifier starting with $ on the left of a reactive assignment is not implicitly declared; $store = value sets the store',
	kind: 'runtime',
	html: '<button>inc</button><p>2</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '4');
	}
});
