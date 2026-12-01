import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern'],
	description: 'Destructuring contexts bind each identifier, with defaults and rest elements, and stay reactive',
	kind: 'runtime',
	html: '<button>name</button><p>[0:1:a:extra,more][1:2:anon:extra]</p><p>[1:2:1][4:none:0]</p>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '[0:1:a:extra,more][1:2:b:extra]');
	}
});
