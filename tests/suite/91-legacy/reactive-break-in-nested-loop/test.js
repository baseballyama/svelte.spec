import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.break'],
	description: 'A break inside a loop in a reactive statement ends the loop only; break $ ends the statement',
	kind: 'runtime',
	html: '<button>inc</button><p>1</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
