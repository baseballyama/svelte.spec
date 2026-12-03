import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.value', 'const.reactive'],
	description: 'In legacy mode a function in a const tag initializer that assigns to a property of the each item updates the template (ported from runtime-legacy/const-tag-invalidate)',
	kind: 'runtime',
	html: '<div>[Y] A <button>Toggle</button></div><div>[N] B <button>Toggle</button></div>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>[N] A <button>Toggle</button></div><div>[Y] B <button>Toggle</button></div>');
	}
});
