import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'A chained assignment updates every legacy state binding it assigns',
	kind: 'runtime',
	html: '<button>go</button><p>0 0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '7 7');
	}
});
