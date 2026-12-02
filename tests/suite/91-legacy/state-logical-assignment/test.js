import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'Logical assignment operators on legacy state update the template; a short-circuited logical assignment leaves the value unchanged',
	kind: 'runtime',
	html: '<button>go</button><p>0 1  kept</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'a b c kept');
	}
});
