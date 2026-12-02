import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'A destructuring assignment updates every legacy state binding of its pattern, including rest elements',
	kind: 'runtime',
	html: '<button>swap</button><button>obj</button><p>1 2 0 []</p>',
	test({ target, assert, flushSync }) {
		const [swap, obj] = target.querySelectorAll('button');
		swap.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2 1 0 []');
		obj.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2 1 5 {"y":6}');
	}
});
