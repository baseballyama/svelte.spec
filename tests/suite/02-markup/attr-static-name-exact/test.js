import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.static-name-exact'],
	description: 'A static defaultvalue (not written defaultValue) is a plain content attribute (client only: the server maps any spelling on an input to value)',
	kind: 'runtime',
	modes: ['client'],
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('input');
		assert.equal(a.getAttribute('defaultvalue'), 'x');
		assert.equal(a.defaultValue, '');
		assert.equal(b.defaultValue, 'x');
		assert.equal(b.value, 'x');
	}
});
