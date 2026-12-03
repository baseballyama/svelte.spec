import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.value-property'],
	description: 'The value property of an input is the empty String while its value attribute is undefined (initially) or null, and follows a String value in between',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<input type="text"><button>s</button><button>n</button><button>u</button>',
	test: ({ target, assert, flushSync }) => {
		const input = /** @type {HTMLInputElement} */ (target.querySelector('input'));
		const [s, n, u] = target.querySelectorAll('button');
		assert.equal(input.value, '');
		s.click();
		flushSync();
		assert.equal(input.value, 'foo');
		n.click();
		flushSync();
		assert.equal(input.value, '');
		s.click();
		flushSync();
		assert.equal(input.value, 'foo');
		u.click();
		flushSync();
		assert.equal(input.value, '');
	}
});
