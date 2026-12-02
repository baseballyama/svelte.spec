import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.change', 'key.equality'],
	description: 'Distinct falsy keys (undefined, null, 0, the empty string, false, 0n, NaN and the string 0) are not equal to each other: each change recreates the content',
	kind: 'runtime',
	html: '<button>next</button><p><span>undefined</span></p>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		for (let i = 1; i < 8; i++) {
			const before = p.querySelector('span');
			button.click();
			flushSync();
			assert.notEqual(p.querySelector('span'), before, 'change ' + i);
		}
		assert.htmlEqual(p.innerHTML, '<span>0</span>');
	}
});
