import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.statement-kinds'],
	description: 'A for statement and a switch statement can be the body of a reactive statement; a break inside them is the ordinary break',
	kind: 'runtime',
	html: '<button>inc</button><p>0,1,4 even</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '0,1,4,9 odd');
	}
});
