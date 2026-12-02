import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration'],
	description: 'An array destructuring reactive assignment implicitly declares each identifier of the pattern, including defaults and rest elements',
	kind: 'runtime',
	html: '<button>set</button><p>1 3 0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '10 none 0');
	}
});
