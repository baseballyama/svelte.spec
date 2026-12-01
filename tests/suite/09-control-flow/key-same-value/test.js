import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.same', 'key.equality'],
	description: 'When the key expression is re-evaluated to a SameValueZero-equal value (including NaN), the content is kept',
	kind: 'runtime',
	html: '<button>add two</button><button>nan</button><p><span>1</span></p><p><span>NaN</span></p>',

	test({ target, assert, flushSync }) {
		const [add, nan] = target.querySelectorAll('button');
		const [p1, p2] = target.querySelectorAll('p');
		const s1 = p1.querySelector('span');
		const s2 = p2.querySelector('span');
		add.click();
		flushSync();
		nan.click();
		flushSync();
		assert.htmlEqual(p1.innerHTML, '<span>3</span>');
		assert.equal(p1.querySelector('span'), s1);
		assert.equal(p2.querySelector('span'), s2);
	}
});
