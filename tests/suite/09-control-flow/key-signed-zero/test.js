import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.equality', 'key.same'],
	description: 'A key that changes between +0 and -0 is unchanged: the content is kept',
	kind: 'runtime',
	html: '<button>flip</button><p><span>+0</span></p>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const span = p.querySelector('span');
		button.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>-0</span>');
		assert.equal(p.querySelector('span'), span);
		button.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>+0</span>');
		assert.equal(p.querySelector('span'), span);
	}
});
