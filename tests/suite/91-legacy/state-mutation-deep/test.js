import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.mutation'],
	description: 'Mutations of nested properties, computed indices and the length of an array held in legacy state update the template',
	kind: 'runtime',
	html: '<button>go</button><button>len</button><p>1 1,2,3 3</p>',
	test({ target, assert, flushSync }) {
		const [go, len] = target.querySelectorAll('button');
		go.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2 1,20,3 3');
		len.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2 1 1');
	}
});
