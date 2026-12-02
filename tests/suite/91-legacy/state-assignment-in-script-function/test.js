import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'Assignments inside a loop of a function of the instance script update the template once the flush runs',
	kind: 'runtime',
	html: '<button>add</button><p></p>',
	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '0,1');
		button.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '0,1,2,3');
	}
});
