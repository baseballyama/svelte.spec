import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'Prefix and postfix update expressions on legacy state update the template and yield the values of ordinary update expressions',
	kind: 'runtime',
	html: '<button>go</button><button>down</button><p>0 </p>',
	test({ target, assert, flushSync }) {
		const [go, down] = target.querySelectorAll('button');
		go.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2 0,2');
		down.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '0 2,0');
	}
});
